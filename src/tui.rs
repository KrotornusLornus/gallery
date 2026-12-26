use crate::config::Config;
use crate::import;
use crate::library::{Library, Video, now_unix, parse_folder_path};
use crate::media;
use crate::mpv::{self, MpvIpc};
use crate::online;
use anyhow::{Context, Result, bail};
use ratatui::backend::CrosstermBackend;
use ratatui::crossterm::event::{
    self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers, KeyboardEnhancementFlags,
    PopKeyboardEnhancementFlags, PushKeyboardEnhancementFlags,
};
use ratatui::crossterm::execute;
use ratatui::crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode,
};
use ratatui::layout::Rect;
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, BorderType, Borders, Clear, Paragraph, Wrap};
use ratatui::{Frame, Terminal};
use ratatui_image::picker::Picker;
use ratatui_image::protocol::StatefulProtocol;
use ratatui_image::{Resize, StatefulImage};
use std::collections::{HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, TryRecvError};
use std::time::{Duration, Instant};

const TOP_HEIGHT: u16 = 1;
const BOTTOM_HEIGHT: u16 = 2;
const GAP_X: u16 = 0;
const GAP_Y: u16 = 0;

struct CachedThumb {
    checksum: Option<String>,
    proto: StatefulProtocol,
    aspect: f64,
}

struct Player {
    child: Child,
    keys: Vec<String>,
}

struct MusicSession {
    ipc: MpvIpc,
    child: Option<Child>,
    keys_by_path: HashMap<String, String>,
    titles_by_path: HashMap<String, String>,
    queue: Vec<String>,
}

impl MusicSession {
    fn key_for_path(&self, path: &str) -> Option<&String> {
        if let Some(key) = self.keys_by_path.get(path) {
            return Some(key);
        }
        let normalized = normalize_local_path(path);
        self.keys_by_path.get(&normalized)
    }

    fn title_for_path(&self, path: &str) -> Option<&String> {
        if let Some(title) = self.titles_by_path.get(path) {
            return Some(title);
        }
        let normalized = normalize_local_path(path);
        self.titles_by_path.get(&normalized)
    }

    fn display_path(&self) -> Option<&str> {
        self.ipc
            .state()
            .path
            .as_deref()
            .or_else(|| self.queue.first().map(String::as_str))
    }

    fn display_key(&self) -> Option<&String> {
        self.display_path().and_then(|path| self.key_for_path(path))
    }

    fn display_title(&self) -> Option<&String> {
        self.display_path()
            .and_then(|path| self.title_for_path(path))
    }
}

fn hydrate_music_session(
    library: &Library,
    ipc: MpvIpc,
    child: Option<Child>,
    playlist: Vec<String>,
) -> Result<MusicSession> {
    let videos = library.list_videos()?;
    let mut by_location: HashMap<String, (String, String)> = HashMap::new();
    let mut by_url: HashMap<String, (String, String)> = HashMap::new();
    for video in &videos {
        let entry = (video.key.clone(), video.display_title());
        for location in &video.locations {
            by_location
                .entry(location.path.clone())
                .or_insert_with(|| entry.clone());
            by_location
                .entry(normalize_local_path(&location.path))
                .or_insert_with(|| entry.clone());
        }
        if let Some(url) = video
            .url
            .as_deref()
            .map(str::trim)
            .filter(|url| !url.is_empty())
        {
            by_url
                .entry(url.to_string())
                .or_insert_with(|| entry.clone());
            if let Some(normalized) = online::normalize_url(url) {
                by_url.entry(normalized).or_insert_with(|| entry.clone());
            }
        }
    }

    let mut keys_by_path = HashMap::new();
    let mut titles_by_path = HashMap::new();
    let mut queue = Vec::new();
    for raw in playlist {
        let path = raw.trim();
        if path.is_empty() {
            continue;
        }
        let normalized_path = normalize_local_path(path);
        let normalized_url = online::normalize_url(path);
        let info = by_location
            .get(path)
            .or_else(|| by_location.get(&normalized_path))
            .or_else(|| by_url.get(path))
            .or_else(|| normalized_url.as_deref().and_then(|url| by_url.get(url)));
        queue.push(path.to_string());
        if let Some((key, title)) = info {
            for alias in [
                path.to_string(),
                normalized_path,
                normalized_url.unwrap_or_default(),
            ] {
                if alias.is_empty() {
                    continue;
                }
                keys_by_path.insert(alias.clone(), key.clone());
                titles_by_path.insert(alias, title.clone());
            }
        }
    }

    Ok(MusicSession {
        ipc,
        child,
        keys_by_path,
        titles_by_path,
        queue,
    })
}

struct UrlImportPicker {
    urls: Vec<String>,
    marked: HashSet<usize>,
    query: String,
    index: usize,
}

impl UrlImportPicker {
    fn new(urls: Vec<String>) -> Self {
        Self {
            urls,
            marked: HashSet::new(),
            query: String::new(),
            index: 0,
        }
    }

    fn filtered(&self) -> Vec<usize> {
        let terms: Vec<String> = self
            .query
            .split_whitespace()
            .map(str::to_lowercase)
            .collect();
        self.urls
            .iter()
            .enumerate()
            .filter(|(_, url)| {
                let lower = url.to_lowercase();
                terms.iter().all(|term| lower.contains(term))
            })
            .map(|(index, _)| index)
            .collect()
    }

    fn move_cursor(&mut self, delta: isize, count: usize) {
        if count == 0 {
            self.index = 0;
            return;
        }
        let current = self.index.min(count - 1) as isize;
        self.index = (current + delta).rem_euclid(count as isize) as usize;
    }
}

#[derive(Clone)]
struct DownloadTarget {
    key: String,
    url: String,
    title: String,
    folder: Option<String>,
}

struct DownloadPopup {
    targets: Vec<DownloadTarget>,
    quality_index: usize,
    destination: String,
}

struct MoveFolderEntry {
    label: String,
    folder: Option<String>,
}

#[derive(Default)]
struct ImportSummary {
    added: usize,
    updated: usize,
    failed: Vec<(String, String)>,
}

struct DownloadSummary {
    succeeded: usize,
    failed: Vec<(String, String)>,
    destinations: Vec<PathBuf>,
    quality: Option<u32>,
}

enum RecordMove {
    Moved,
    Assigned,
    Unchanged,
}

struct GridMetrics {
    grid: Rect,
    cols: usize,
    rows: usize,
    box_w: u16,
    box_h: u16,
    slot_w: u16,
    slot_h: u16,
}

pub fn run(config: Config, library: Library) -> Result<()> {
    enable_raw_mode().context("enable raw mode")?;
    if let Err(error) = execute!(io::stdout(), EnterAlternateScreen) {
        let _ = disable_raw_mode();
        return Err(error.into());
    }

    let original_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let _ = disable_raw_mode();
        let _ = execute!(
            io::stdout(),
            PopKeyboardEnhancementFlags,
            LeaveAlternateScreen
        );
        original_hook(info);
    }));

    let backend = CrosstermBackend::new(io::stdout());
    let mut terminal = Terminal::new(backend)?;

    let picker = Picker::from_query_stdio().unwrap_or_else(|_| Picker::halfblocks());
    let flags = KeyboardEnhancementFlags::DISAMBIGUATE_ESCAPE_CODES
        | KeyboardEnhancementFlags::REPORT_ALTERNATE_KEYS
        | KeyboardEnhancementFlags::REPORT_ALL_KEYS_AS_ESCAPE_CODES;
    let _ = execute!(io::stdout(), PushKeyboardEnhancementFlags(flags));

    let result = run_loop(&mut terminal, config, library, picker);

    let _ = execute!(
        io::stdout(),
        PopKeyboardEnhancementFlags,
        LeaveAlternateScreen
    );
    let _ = disable_raw_mode();
    let _ = terminal.show_cursor();
    result
}

fn run_loop(
    terminal: &mut Terminal<CrosstermBackend<io::Stdout>>,
    config: Config,
    library: Library,
    picker: Picker,
) -> Result<()> {
    let mut app = App::new(config, library, picker)?;
    if app.items.is_empty() {
        app.start_scan();
    }
    app.needs_clear = true;

    let mut dirty = true;
    loop {
        let size = terminal.size()?;
        let area = Rect::new(0, 0, size.width, size.height);
        if dirty {
            app.update_scroll(area);
            if app.needs_clear {
                terminal.clear()?;
                app.needs_clear = false;
            }
            app.prepare_visible(area);
            terminal.draw(|frame| app.draw(frame))?;
            dirty = false;
        }

        if event::poll(Duration::from_millis(200)).context("poll terminal events")? {
            match event::read().context("read terminal event")? {
                Event::Key(key) => {
                    app.handle_key(area, key);
                    dirty = true;
                }
                Event::Resize(_, _) => {
                    app.needs_clear = true;
                    dirty = true;
                }
                _ => {}
            }
        }
        if app.poll_players() {
            dirty = true;
        }
        if app.poll_music() {
            dirty = true;
        }
        if app.poll_scan() {
            dirty = true;
        }
        if app.poll_clipboard() {
            dirty = true;
        }
        if app.poll_import() {
            dirty = true;
        }
        if app.poll_download() {
            dirty = true;
        }
        if app.should_quit {
            break;
        }
    }
    Ok(())
}

struct App {
    config: Config,
    lib: Library,
    picker: Picker,
    items: Vec<Video>,
    current: usize,
    top_row: usize,
    marked: HashSet<String>,
    hidden: HashSet<String>,
    overlay_names: bool,
    show_info: bool,
    show_help: bool,
    search_open: bool,
    search_input: String,
    folder_index: usize,
    folders: Vec<String>,
    query: String,
    total_visible: usize,
    thumb_size: u16,
    thumbs: HashMap<String, CachedThumb>,
    failed_thumbs: HashSet<String>,
    players: Vec<Player>,
    music: Option<MusicSession>,
    music_mode: bool,
    music_big_view: bool,
    scan_rx: Option<Receiver<std::result::Result<import::ScanSummary, String>>>,
    clipboard_rx: Option<Receiver<std::result::Result<Vec<String>, String>>>,
    import_rx: Option<Receiver<std::result::Result<ImportSummary, String>>>,
    download_rx: Option<Receiver<std::result::Result<DownloadSummary, String>>>,
    online_menu_open: bool,
    online_menu_index: usize,
    online_url_picker: Option<UrlImportPicker>,
    url_list_open: bool,
    url_list_input: String,
    download_popup: Option<DownloadPopup>,
    move_folder_open: bool,
    move_folder_input: String,
    move_folder_index: usize,
    move_folder_targets: Vec<String>,
    status: String,
    status_notice: Option<(String, Instant)>,
    needs_clear: bool,
    should_quit: bool,
}

impl App {
    fn new(config: Config, lib: Library, picker: Picker) -> Result<Self> {
        let thumb_size = config.thumb_size;
        let mut app = Self {
            config,
            lib,
            picker,
            items: Vec::new(),
            current: 0,
            top_row: 0,
            marked: HashSet::new(),
            hidden: HashSet::new(),
            overlay_names: true,
            show_info: false,
            show_help: false,
            search_open: false,
            search_input: String::new(),
            folder_index: 0,
            folders: Vec::new(),
            query: String::new(),
            total_visible: 0,
            thumb_size,
            thumbs: HashMap::new(),
            failed_thumbs: HashSet::new(),
            players: Vec::new(),
            music: None,
            music_mode: false,
            music_big_view: false,
            scan_rx: None,
            clipboard_rx: None,
            import_rx: None,
            download_rx: None,
            online_menu_open: false,
            online_menu_index: 0,
            online_url_picker: None,
            url_list_open: false,
            url_list_input: String::new(),
            download_popup: None,
            move_folder_open: false,
            move_folder_input: String::new(),
            move_folder_index: 0,
            move_folder_targets: Vec::new(),
            status: String::new(),
            status_notice: None,
            needs_clear: false,
            should_quit: false,
        };
        app.refresh()?;
        if let Err(error) = app.attach_existing_music() {
            app.status = format!("Music attach failed: {}", first_line(&format!("{error:#}")));
        }
        Ok(app)
    }

    fn refresh(&mut self) -> Result<()> {
        let current_key = self.items.get(self.current).map(|video| video.key.clone());
        let videos = self.lib.list_videos()?;
        let available: HashSet<String> = videos
            .iter()
            .filter(|video| !self.hidden.contains(&video.key))
            .map(|video| video.key.clone())
            .collect();
        self.total_visible = available.len();
        let videos_root = std::fs::canonicalize(&self.config.videos_root)
            .unwrap_or_else(|_| self.config.videos_root.clone());
        let mut folder_set = HashSet::new();
        for video in videos.iter().filter(|video| available.contains(&video.key)) {
            for folder in video_folders(video, &videos_root) {
                add_folder_ancestors(&folder, &mut folder_set);
            }
        }
        self.folders = folder_set.into_iter().collect();
        self.folders.sort_by_key(|folder| folder.to_lowercase());
        let mut items: Vec<Video> = videos
            .into_iter()
            .filter(|video| available.contains(&video.key))
            .collect();
        let folder_filter = self.query.trim();
        if !folder_filter.is_empty() {
            items.retain(|video| video_in_folder(video, folder_filter, &videos_root));
        }
        self.items = items;
        self.marked.retain(|key| available.contains(key));
        self.thumbs.retain(|key, _| available.contains(key));

        if let Some(key) = current_key {
            if let Some(position) = self.items.iter().position(|video| video.key == key) {
                self.current = position;
            } else if self.current >= self.items.len() {
                self.current = self.items.len().saturating_sub(1);
            }
        } else if self.current >= self.items.len() {
            self.current = self.items.len().saturating_sub(1);
        }
        Ok(())
    }

    fn start_scan(&mut self) {
        if self.scan_rx.is_some() {
            self.status = "Scan already running".to_string();
            return;
        }
        let config = self.config.clone();
        self.status = format!("Scanning {}...", config.videos_root.display());
        self.failed_thumbs.clear();
        let (sender, receiver) = mpsc::channel();
        self.scan_rx = Some(receiver);
        std::thread::spawn(move || {
            let result = (|| -> anyhow::Result<import::ScanSummary> {
                let mut library = Library::open(&config.db_path())?;
                import::scan_folder(&mut library, &config, &config.videos_root)
            })()
            .map_err(|error| format!("{error:#}"));
            let _ = sender.send(result);
        });
    }

    fn poll_scan(&mut self) -> bool {
        let Some(receiver) = self.scan_rx.as_ref() else {
            return false;
        };
        match receiver.try_recv() {
            Ok(result) => {
                self.scan_rx = None;
                match result {
                    Ok(summary) => {
                        self.status = import::format_scan_summary(&summary);
                        self.needs_clear = true;
                        if let Err(error) = self.refresh() {
                            self.status = format!("Refresh failed: {error:#}");
                        }
                    }
                    Err(error) => {
                        self.status = format!("Scan failed: {}", first_line(&error));
                    }
                }
                true
            }
            Err(TryRecvError::Empty) => false,
            Err(TryRecvError::Disconnected) => {
                self.scan_rx = None;
                self.status = "Scan failed: worker disconnected".to_string();
                true
            }
        }
    }

    fn poll_clipboard(&mut self) -> bool {
        let Some(receiver) = self.clipboard_rx.as_ref() else {
            return false;
        };
        match receiver.try_recv() {
            Ok(result) => {
                self.clipboard_rx = None;
                match result {
                    Ok(urls) if urls.is_empty() => {
                        self.show_notice("No HTTP/HTTPS URLs in clipboard history".to_string());
                    }
                    Ok(urls) => {
                        let count = urls.len();
                        self.online_url_picker = Some(UrlImportPicker::new(urls));
                        self.show_notice(format!("Clipboard URLs: {count} found"));
                        self.needs_clear = true;
                    }
                    Err(error) => {
                        self.show_notice(format!("Clipboard failed: {}", first_line(&error)));
                    }
                }
                true
            }
            Err(TryRecvError::Empty) => false,
            Err(TryRecvError::Disconnected) => {
                self.clipboard_rx = None;
                self.status = "Clipboard failed: worker disconnected".to_string();
                true
            }
        }
    }

    fn poll_import(&mut self) -> bool {
        let Some(receiver) = self.import_rx.as_ref() else {
            return false;
        };
        match receiver.try_recv() {
            Ok(result) => {
                self.import_rx = None;
                match result {
                    Ok(summary) => {
                        let mut status = format!(
                            "Online import: {} added, {} updated",
                            summary.added, summary.updated
                        );
                        if let Some((_, error)) = summary.failed.first() {
                            status.push_str(&format!(
                                ", {} failed ({})",
                                summary.failed.len(),
                                first_line(error)
                            ));
                        }
                        self.show_notice(status);
                        self.failed_thumbs.clear();
                        self.needs_clear = true;
                        if let Err(error) = self.refresh() {
                            self.status = format!("Refresh failed: {error:#}");
                        }
                    }
                    Err(error) => {
                        self.show_notice(format!("Online import failed: {}", first_line(&error)));
                    }
                }
                true
            }
            Err(TryRecvError::Empty) => false,
            Err(TryRecvError::Disconnected) => {
                self.import_rx = None;
                self.status = "Online import failed: worker disconnected".to_string();
                true
            }
        }
    }

    fn poll_download(&mut self) -> bool {
        let Some(receiver) = self.download_rx.as_ref() else {
            return false;
        };
        match receiver.try_recv() {
            Ok(result) => {
                self.download_rx = None;
                match result {
                    Ok(summary) => {
                        let destination_text = summarize_destinations(&summary.destinations);
                        let mut status = format!(
                            "Downloaded {} video(s) at {} to {}",
                            summary.succeeded,
                            online::quality_label(summary.quality),
                            destination_text
                        );
                        if let Some((_, error)) = summary.failed.first() {
                            status.push_str(&format!(
                                ", {} failed ({})",
                                summary.failed.len(),
                                first_line(error)
                            ));
                        }
                        self.show_notice(status);
                        self.failed_thumbs.clear();
                        self.needs_clear = true;
                        if let Err(error) = self.refresh() {
                            self.status = format!("Refresh failed: {error:#}");
                        }
                    }
                    Err(error) => {
                        self.show_notice(format!("Download failed: {}", first_line(&error)));
                    }
                }
                true
            }
            Err(TryRecvError::Empty) => false,
            Err(TryRecvError::Disconnected) => {
                self.download_rx = None;
                self.status = "Download failed: worker disconnected".to_string();
                true
            }
        }
    }

    fn show_notice(&mut self, text: String) {
        self.status = text.clone();
        self.status_notice = Some((text, Instant::now() + Duration::from_secs(10)));
    }

    fn open_online_menu(&mut self) {
        self.online_menu_open = true;
        self.online_menu_index = 0;
        self.status = "URL import: choose a source".to_string();
        self.needs_clear = true;
    }

    fn choose_online_menu(&mut self, option: usize) {
        self.online_menu_open = false;
        self.needs_clear = true;
        if option == 0 {
            if self.clipboard_rx.is_some() {
                self.status = "Clipboard read already running".to_string();
                return;
            }
            let (sender, receiver) = mpsc::channel();
            self.clipboard_rx = Some(receiver);
            self.status = "Reading clipboard history...".to_string();
            std::thread::spawn(move || {
                let result = online::read_clipboard_urls().map_err(|error| format!("{error:#}"));
                let _ = sender.send(result);
            });
        } else {
            self.url_list_open = true;
            self.url_list_input.clear();
            self.status = "URL import: enter URLs, Ctrl+S to import".to_string();
        }
    }

    fn submit_url_list(&mut self) {
        let urls = online::extract_urls(&self.url_list_input);
        if urls.is_empty() {
            self.status = "No HTTP/HTTPS URLs found".to_string();
            return;
        }
        self.url_list_open = false;
        self.needs_clear = true;
        self.start_online_import(urls);
    }

    fn start_online_import(&mut self, urls: Vec<String>) {
        if urls.is_empty() {
            self.status = "No HTTP/HTTPS URLs found".to_string();
            return;
        }
        if self.import_rx.is_some() {
            self.status = "Online import already running".to_string();
            return;
        }
        let mut seen = HashSet::new();
        let urls: Vec<String> = urls
            .into_iter()
            .filter(|url| seen.insert(url.clone()))
            .collect();
        let count = urls.len();
        let config = self.config.clone();
        let folder = {
            let filter = self.query.trim();
            (!filter.is_empty()).then(|| filter.to_string())
        };
        let (sender, receiver) = mpsc::channel();
        self.import_rx = Some(receiver);
        self.status = format!("Importing {count} online URL(s)...");
        std::thread::spawn(move || {
            let result = (|| -> Result<ImportSummary> {
                let mut library = Library::open(&config.db_path())?;
                let mut summary = ImportSummary::default();
                for url in urls {
                    match online::import_url_in_folder(
                        &mut library,
                        &config,
                        &url,
                        folder.as_deref(),
                    ) {
                        Ok(outcome) => {
                            if outcome.created {
                                summary.added += 1;
                            } else {
                                summary.updated += 1;
                            }
                        }
                        Err(error) => {
                            summary.failed.push((url, format!("{error:#}")));
                        }
                    }
                }
                Ok(summary)
            })();
            let _ = sender.send(result.map_err(|error| format!("{error:#}")));
        });
    }

    fn open_download_popup(&mut self) {
        if self.download_rx.is_some() {
            self.status = "Download already running".to_string();
            return;
        }
        let has_marked = !self.marked.is_empty();
        let candidates: Vec<&Video> = if has_marked {
            self.items
                .iter()
                .filter(|video| self.marked.contains(&video.key))
                .collect()
        } else {
            self.items.get(self.current).into_iter().collect()
        };
        let targets: Vec<DownloadTarget> = candidates
            .into_iter()
            .filter_map(|video| {
                video
                    .url
                    .as_deref()
                    .filter(|url| !url.trim().is_empty())
                    .map(|url| DownloadTarget {
                        key: video.key.clone(),
                        url: url.to_string(),
                        title: video.display_title(),
                        folder: video
                            .folder
                            .as_deref()
                            .and_then(|raw| parse_folder_path(raw).ok().flatten()),
                    })
            })
            .collect();
        if targets.is_empty() {
            self.status = if has_marked {
                "No online videos selected to download".to_string()
            } else {
                "Selected video has no URL to download".to_string()
            };
            return;
        }
        let resolved: Vec<PathBuf> = targets
            .iter()
            .map(|target| download_destination(&self.config, target.folder.as_deref()))
            .collect();
        let same_destination = resolved.windows(2).all(|pair| pair[0] == pair[1]);
        let destination = if same_destination {
            resolved
                .first()
                .map(|path| path.to_string_lossy().into_owned())
                .unwrap_or_default()
        } else {
            String::new()
        };
        let quality_index = online::DOWNLOAD_QUALITY_PRESETS
            .iter()
            .position(|height| *height == Some(online::DOWNLOAD_DEFAULT_HEIGHT))
            .unwrap_or(0);
        self.download_popup = Some(DownloadPopup {
            targets,
            quality_index,
            destination,
        });
        self.status = "Download: choose quality and destination".to_string();
        self.needs_clear = true;
    }

    fn start_downloads(&mut self, popup: DownloadPopup) {
        if self.download_rx.is_some() {
            self.status = "Download already running".to_string();
            return;
        }
        let quality = online::DOWNLOAD_QUALITY_PRESETS
            .get(popup.quality_index)
            .copied()
            .unwrap_or(Some(online::DOWNLOAD_DEFAULT_HEIGHT));
        let destination_override = if popup.destination.trim().is_empty() {
            None
        } else {
            Some(PathBuf::from(popup.destination.trim()))
        };
        let config = self.config.clone();
        let resolved_destinations: Vec<PathBuf> = popup
            .targets
            .iter()
            .map(|target| {
                destination_override
                    .clone()
                    .unwrap_or_else(|| download_destination(&config, target.folder.as_deref()))
            })
            .collect();
        let destination_text = summarize_destinations(&resolved_destinations);
        let target_count = popup.targets.len();
        let (sender, receiver) = mpsc::channel();
        self.download_rx = Some(receiver);
        self.status = format!(
            "Downloading {target_count} video(s) at {} to {destination_text}...",
            online::quality_label(quality)
        );
        std::thread::spawn(move || {
            let result = (|| -> Result<DownloadSummary> {
                let mut library = Library::open(&config.db_path())?;
                let mut summary = DownloadSummary {
                    succeeded: 0,
                    failed: Vec::new(),
                    destinations: Vec::new(),
                    quality,
                };
                for target in popup.targets {
                    let destination = destination_override
                        .clone()
                        .unwrap_or_else(|| download_destination(&config, target.folder.as_deref()));
                    if !summary
                        .destinations
                        .iter()
                        .any(|existing| existing == &destination)
                    {
                        summary.destinations.push(destination.clone());
                    }
                    let outcome =
                        online::download_online_video(&config, &target.url, quality, &destination)
                            .and_then(|path| {
                                let imported = import::import_local_file_for_record(
                                    &mut library,
                                    &config,
                                    &path,
                                    &target.key,
                                )?;
                                let folder = folder_for_download_destination(&config, &destination);
                                if imported.video.folder.as_deref() != folder.as_deref() {
                                    library.set_video_folder(
                                        &target.key,
                                        folder.as_deref(),
                                        now_unix(),
                                    )?;
                                }
                                Ok(imported)
                            });
                    match outcome {
                        Ok(_) => summary.succeeded += 1,
                        Err(error) => {
                            summary.failed.push((target.title, format!("{error:#}")));
                        }
                    }
                }
                Ok(summary)
            })();
            let _ = sender.send(result.map_err(|error| format!("{error:#}")));
        });
    }

    fn open_move_folder(&mut self) {
        let has_marked = !self.marked.is_empty();
        let keys: Vec<String> = if has_marked {
            self.items
                .iter()
                .filter(|video| self.marked.contains(&video.key))
                .map(|video| video.key.clone())
                .collect()
        } else {
            self.items
                .get(self.current)
                .map(|video| vec![video.key.clone()])
                .unwrap_or_default()
        };
        if keys.is_empty() {
            self.status = if has_marked {
                "No selected videos to move".to_string()
            } else {
                "No video selected to move".to_string()
            };
            return;
        }
        self.move_folder_targets = keys;
        self.move_folder_input.clear();
        self.move_folder_index = 0;
        self.move_folder_open = true;
        self.status = format!(
            "Move {} video(s): choose destination folder",
            self.move_folder_targets.len()
        );
        self.needs_clear = true;
    }

    fn move_folder_entries(&self) -> Vec<MoveFolderEntry> {
        let raw = self.move_folder_input.trim();
        if raw.is_empty() {
            let mut entries = vec![MoveFolderEntry {
                label: "(Videos root)".to_string(),
                folder: None,
            }];
            entries.extend(self.folders.iter().cloned().map(|folder| MoveFolderEntry {
                label: folder.clone(),
                folder: Some(folder),
            }));
            return entries;
        }

        let needle = raw.trim_matches(['/', '\\']).to_lowercase();
        let mut entries: Vec<MoveFolderEntry> = self
            .folders
            .iter()
            .filter(|folder| fuzzy_match(folder, &needle))
            .cloned()
            .map(|folder| MoveFolderEntry {
                label: folder.clone(),
                folder: Some(folder),
            })
            .collect();
        if let Ok(Some(folder)) = parse_folder_path(raw) {
            if let Some(existing) = self
                .folders
                .iter()
                .find(|candidate| candidate.eq_ignore_ascii_case(&folder))
            {
                if !entries.iter().any(|entry| {
                    entry
                        .folder
                        .as_deref()
                        .is_some_and(|candidate| candidate.eq_ignore_ascii_case(existing))
                }) {
                    entries.insert(
                        0,
                        MoveFolderEntry {
                            label: existing.clone(),
                            folder: Some(existing.clone()),
                        },
                    );
                }
            } else {
                entries.push(MoveFolderEntry {
                    label: format!("{folder} (new folder)"),
                    folder: Some(folder),
                });
            }
        }
        entries
    }

    fn move_folder_cursor(&mut self, delta: isize) {
        let entries = self.move_folder_entries();
        if entries.is_empty() {
            self.move_folder_index = 0;
            return;
        }
        let last = entries.len() - 1;
        let current = self.move_folder_index.min(last) as isize;
        self.move_folder_index = (current + delta).clamp(0, last as isize) as usize;
    }

    fn cancel_move_folder(&mut self) {
        self.move_folder_open = false;
        self.move_folder_input.clear();
        self.move_folder_index = 0;
        self.move_folder_targets.clear();
        self.status = "Move cancelled".to_string();
        self.needs_clear = true;
    }

    fn commit_move_folder(&mut self) {
        let raw = self.move_folder_input.trim().to_string();
        if let Err(error) = parse_folder_path(&raw) {
            self.status = format!("Invalid folder: {error}");
            self.needs_clear = true;
            return;
        }
        let entries = self.move_folder_entries();
        if entries.is_empty() {
            self.status = "No matching destination folder".to_string();
            self.needs_clear = true;
            return;
        }
        let selected = entries[self.move_folder_index.min(entries.len() - 1)]
            .folder
            .clone();
        let keys = std::mem::take(&mut self.move_folder_targets);
        self.move_folder_open = false;
        self.move_folder_input.clear();
        self.move_folder_index = 0;
        self.needs_clear = true;
        self.apply_move_to_folder(&keys, selected);
    }

    fn apply_move_to_folder(&mut self, keys: &[String], target: Option<String>) {
        let mut moved = 0usize;
        let mut assigned = 0usize;
        let mut unchanged = 0usize;
        let mut failed: Vec<(String, String)> = Vec::new();
        for key in keys {
            match self.move_video_to_folder(key, target.as_deref()) {
                Ok(RecordMove::Moved) => moved += 1,
                Ok(RecordMove::Assigned) => assigned += 1,
                Ok(RecordMove::Unchanged) => unchanged += 1,
                Err(error) => failed.push((key.clone(), format!("{error:#}"))),
            }
        }
        if let Err(error) = self.refresh() {
            self.status = format!("Refresh failed: {error:#}");
            return;
        }
        let label = target.as_deref().unwrap_or("(Videos root)");
        let mut parts = Vec::new();
        if moved > 0 {
            parts.push(format!("moved {moved} local video(s)"));
        }
        if assigned > 0 {
            parts.push(format!("assigned {assigned} video(s)"));
        }
        if unchanged > 0 {
            parts.push(format!("{unchanged} already in place"));
        }
        let mut status = if parts.is_empty() {
            "Nothing moved".to_string()
        } else {
            format!("{} to {label}", parts.join(", "))
        };
        if let Some((_, error)) = failed.first() {
            status.push_str(&format!(
                ", {} failed ({})",
                failed.len(),
                first_line(error)
            ));
        }
        self.show_notice(status);
    }

    fn move_video_to_folder(&mut self, key: &str, target: Option<&str>) -> Result<RecordMove> {
        let Some(video) = self.lib.get_video(key)? else {
            bail!("record not found: {key}");
        };
        let now = now_unix();
        let local_path = video.existing_local_path().map(str::to_string);
        if let Some(old_path) = local_path {
            let source =
                std::fs::canonicalize(&old_path).unwrap_or_else(|_| PathBuf::from(&old_path));
            let target_dir = download_destination(&self.config, target);
            std::fs::create_dir_all(&target_dir)
                .with_context(|| format!("create destination folder {}", target_dir.display()))?;
            let target_dir = std::fs::canonicalize(&target_dir).unwrap_or(target_dir);
            if source.parent() == Some(target_dir.as_path()) {
                if video.folder.as_deref() == target {
                    return Ok(RecordMove::Unchanged);
                }
                self.lib.set_video_folder(key, target, now)?;
                return Ok(RecordMove::Assigned);
            }
            let file_name = source.file_name().ok_or_else(|| {
                anyhow::anyhow!("video path has no filename: {}", source.display())
            })?;
            let destination = unique_file_destination(&target_dir, file_name);
            move_file(&source, &destination)?;
            let new_path = destination.to_string_lossy().into_owned();
            if let Err(error) = self
                .lib
                .relocate_video_location(key, &old_path, &new_path, target, now)
            {
                let _ = move_file(&destination, &source);
                return Err(error);
            }
            Ok(RecordMove::Moved)
        } else {
            if video.folder.as_deref() == target {
                return Ok(RecordMove::Unchanged);
            }
            self.lib.set_video_folder(key, target, now)?;
            Ok(RecordMove::Assigned)
        }
    }

    fn metrics(&self, area: Rect) -> GridMetrics {
        let top = TOP_HEIGHT.min(area.height);
        let bottom = BOTTOM_HEIGHT.min(area.height.saturating_sub(top));
        let grid = Rect::new(
            area.x,
            area.y + top,
            area.width,
            area.height.saturating_sub(top).saturating_sub(bottom),
        );
        let font = self.picker.font_size();
        let font_w = font.width.max(1) as u32;
        let font_h = font.height.max(1) as u32;
        let size = self.thumb_size.max(1) as u32;
        let desired_w = size.div_ceil(font_w).max(3) as u16;
        let cols = if grid.width == 0 {
            1
        } else {
            (grid.width / desired_w).max(1) as usize
        };
        let cols_u16 = cols.min(u16::MAX as usize) as u16;
        let usable_w = grid
            .width
            .saturating_sub(GAP_X.saturating_mul(cols_u16.saturating_sub(1)));
        let box_w = (usable_w / cols_u16.max(1)).max(3);
        let box_h = ((box_w as f64 * font_w as f64 / font_h as f64).round() as u32)
            .clamp(3, u16::MAX as u32) as u16;
        let slot_w = box_w.saturating_add(GAP_X);
        let slot_h = box_h.saturating_add(GAP_Y);
        let rows = if grid.height < box_h {
            1
        } else {
            ((grid.height.saturating_add(GAP_Y) / slot_h).max(1)) as usize
        };
        GridMetrics {
            grid,
            cols,
            rows,
            box_w,
            box_h,
            slot_w,
            slot_h,
        }
    }

    fn update_scroll(&mut self, area: Rect) {
        let metrics = self.metrics(area);
        if self.items.is_empty() {
            self.top_row = 0;
            return;
        }
        let previous_top = self.top_row;
        let current_row = self.current / metrics.cols;
        if current_row < self.top_row {
            self.top_row = current_row;
        }
        if current_row >= self.top_row.saturating_add(metrics.rows) {
            self.top_row = current_row + 1 - metrics.rows;
        }
        let last_row = (self.items.len() - 1) / metrics.cols;
        let max_top = last_row.saturating_sub(metrics.rows.saturating_sub(1));
        if self.top_row > max_top {
            self.top_row = max_top;
        }
        if self.top_row != previous_top {
            self.needs_clear = true;
        }
    }

    fn prepare_visible(&mut self, area: Rect) {
        let metrics = self.metrics(area);
        if self.music_mode && self.music_big_view {
            let key = self
                .music
                .as_ref()
                .and_then(|session| session.display_key())
                .cloned();
            if let Some(key) = key {
                if let Ok(Some(video)) = self.lib.get_video(&key) {
                    self.ensure_cached_thumbnail(&key, video);
                }
            }
        }
        if self.items.is_empty() {
            return;
        }
        let start = self.top_row.saturating_mul(metrics.cols);
        let end = start
            .saturating_add(metrics.cols.saturating_mul(metrics.rows))
            .min(self.items.len());
        for index in start..end {
            let key = self.items[index].key.clone();
            let video = self.items[index].clone();
            if let Some(updated) = self.ensure_cached_thumbnail(&key, video) {
                self.items[index] = updated;
            }
        }
    }

    fn ensure_cached_thumbnail(&mut self, key: &str, mut video: Video) -> Option<Video> {
        if self.failed_thumbs.contains(key) {
            return None;
        }
        let current_checksum = video.thumb_checksum.clone();
        if self
            .thumbs
            .get(key)
            .is_some_and(|cached| cached.checksum == current_checksum)
        {
            return None;
        }

        let thumb_present = video
            .thumb_path
            .as_deref()
            .map(|name| self.config.thumb_file(name).is_file())
            .unwrap_or(false);
        if !thumb_present {
            match import::ensure_thumbnail(&mut self.lib, &self.config, &video) {
                Ok(Some(updated)) => video = updated,
                Ok(None) => {}
                Err(error) => {
                    self.failed_thumbs.insert(key.to_string());
                    self.status = format!(
                        "Thumbnail failed for {}: {}",
                        video.display_title(),
                        first_line(&format!("{error:#}"))
                    );
                    return None;
                }
            }
        }

        let Some(name) = video.thumb_path.clone() else {
            return None;
        };
        let path = self.config.thumb_file(&name);
        let checksum = video.thumb_checksum.clone();
        match load_thumbnail(&self.picker, &path) {
            Ok((proto, aspect)) => {
                self.thumbs.insert(
                    key.to_string(),
                    CachedThumb {
                        checksum,
                        proto,
                        aspect,
                    },
                );
                Some(video)
            }
            Err(error) => {
                self.status = format!("Thumbnail failed for {}: {error}", video.display_title());
                self.failed_thumbs.insert(key.to_string());
                None
            }
        }
    }

    fn draw(&mut self, frame: &mut Frame) {
        let area = frame.area();
        self.draw_top(frame, area);
        if self.music_mode && self.music_big_view {
            self.draw_music_view(frame, area);
        } else {
            self.draw_gallery(frame, area);
        }
        self.draw_bottom(frame, area);
        if self.show_info {
            self.draw_info(frame, area);
        } else if self.show_help {
            self.draw_help(frame, area);
        } else if self.search_open {
            self.draw_search(frame, area);
        } else if self.move_folder_open {
            self.draw_move_folder(frame, area);
        } else if self.online_menu_open {
            self.draw_online_menu(frame, area);
        } else if self.online_url_picker.is_some() {
            self.draw_url_picker(frame, area);
        } else if self.url_list_open {
            self.draw_url_list(frame, area);
        } else if self.download_popup.is_some() {
            self.draw_download_popup(frame, area);
        }
    }

    fn draw_gallery(&mut self, frame: &mut Frame, area: Rect) {
        let metrics = self.metrics(area);
        if self.items.is_empty() {
            let query = self.query.trim();
            let message = if query.is_empty() {
                format!(
                    "No videos in the library.\nPress s to scan {}",
                    self.config.videos_root.display()
                )
            } else {
                format!("No videos in folder \"{query}\".\nPress / to pick another folder.")
            };
            let paragraph = Paragraph::new(message)
                .wrap(Wrap { trim: true })
                .style(Style::default().fg(Color::DarkGray));
            frame.render_widget(paragraph, metrics.grid);
            return;
        }

        let playing = self.playing_keys();
        let font = self.picker.font_size();
        let start = self.top_row.saturating_mul(metrics.cols);
        let end = start
            .saturating_add(metrics.cols.saturating_mul(metrics.rows))
            .min(self.items.len());
        for index in start..end {
            let row = index / metrics.cols;
            let col = index % metrics.cols;
            let rel_row = row - self.top_row;
            let cell_x = metrics.grid.x + (col as u16) * metrics.slot_w;
            let cell_y = metrics.grid.y + (rel_row as u16) * metrics.slot_h;
            if cell_x >= metrics.grid.right() || cell_y >= metrics.grid.bottom() {
                continue;
            }
            let box_rect = Rect::new(
                cell_x,
                cell_y,
                metrics.box_w.min(metrics.grid.right() - cell_x),
                metrics.box_h.min(metrics.grid.bottom() - cell_y),
            );
            if box_rect.width < 3 || box_rect.height < 3 {
                continue;
            }

            let key = self.items[index].key.clone();
            let is_current = index == self.current;
            let is_marked = self.marked.contains(&key);
            let is_playing = playing.contains(&key);
            let (color, border_type, bold) = border_visual(is_current, is_marked, is_playing);
            let mut border_style = Style::default().fg(color);
            if bold {
                border_style = border_style.add_modifier(Modifier::BOLD);
            }
            let block = Block::default()
                .borders(Borders::ALL)
                .border_type(border_type)
                .border_style(border_style);
            let inner = block.inner(box_rect);
            frame.render_widget(block, box_rect);
            if inner.width == 0 || inner.height == 0 {
                continue;
            }

            if let Some(cached) = self.thumbs.get_mut(&key) {
                let content = fit_content_rect(inner, cached.aspect, font.width, font.height);
                if content.width == 0 || content.height == 0 {
                    continue;
                }
                let image =
                    StatefulImage::<StatefulProtocol>::default().resize(Resize::Scale(None));
                frame.render_stateful_widget(image, content, &mut cached.proto);
            } else {
                let placeholder = if self.failed_thumbs.contains(&key) {
                    "[error]"
                } else {
                    "[no thumb]"
                };
                frame.render_widget(
                    Paragraph::new(placeholder).style(Style::default().fg(Color::DarkGray)),
                    inner,
                );
            }
        }
    }

    fn music_detail(&self, session: &MusicSession) -> String {
        let state = session.ipc.state();
        let mut parts: Vec<String> = Vec::new();
        match (state.time_pos, state.duration) {
            (Some(pos), Some(dur)) => parts.push(format!(
                "{}/{}",
                media::format_duration(pos),
                media::format_duration(dur)
            )),
            (Some(pos), None) => parts.push(media::format_duration(pos)),
            _ => {}
        }
        if let Some(volume) = state.volume {
            parts.push(format!("vol {:.0}", volume));
        }
        if state.playlist_count > 0 && state.playlist_pos >= 0 {
            parts.push(format!(
                "track {}/{}",
                state.playlist_pos + 1,
                state.playlist_count
            ));
        } else if state.path.is_none() && !state.idle_active && !session.queue.is_empty() {
            parts.push(format!("track 1/{}", session.queue.len()));
        }
        parts.join(" | ")
    }

    fn music_status_line(&self) -> Option<String> {
        let session = self.music.as_ref()?;
        let state = session.ipc.state();
        if state.idle_active {
            return Some("Idle: mpv".to_string());
        }
        let state_text = if state.paused {
            "Paused"
        } else if state.path.is_some() {
            "Playing"
        } else {
            "Starting"
        };
        let title = session
            .display_title()
            .map(String::as_str)
            .unwrap_or("unknown track");
        let detail = self.music_detail(session);
        if detail.is_empty() {
            Some(format!("{state_text}: {title}"))
        } else {
            Some(format!("{state_text}: {title} | {detail}"))
        }
    }

    fn draw_music_view(&mut self, frame: &mut Frame, area: Rect) {
        let content = Rect::new(area.x, area.y, area.width, area.height.saturating_sub(1));
        if content.width == 0 || content.height == 0 {
            return;
        }
        let Some(session) = self.music.as_ref() else {
            let block = Block::default()
                .title(" Music ")
                .borders(Borders::ALL)
                .border_type(BorderType::Double)
                .border_style(Style::default().fg(Color::Yellow));
            let inner = block.inner(content);
            frame.render_widget(block, content);
            let lines = vec![
                Line::from("No music playing."),
                Line::from(""),
                Line::from("Press Enter in music mode to play selected or marked tracks as audio."),
                Line::from(""),
                Line::from("Tab: back to gallery  |  m: leave music mode"),
            ];
            frame.render_widget(
                Paragraph::new(lines)
                    .wrap(Wrap { trim: true })
                    .style(Style::default().fg(Color::Gray)),
                inner,
            );
            return;
        };

        let state = session.ipc.state();
        let current_key = session.display_key().cloned();
        let current_title = session
            .display_title()
            .cloned()
            .unwrap_or_else(|| "Unknown track".to_string());
        let queue: Vec<(String, bool)> = session
            .queue
            .iter()
            .map(|path| {
                let title = session.title_for_path(path).cloned().unwrap_or_else(|| {
                    Path::new(path)
                        .file_name()
                        .map(|name| name.to_string_lossy().into_owned())
                        .unwrap_or_else(|| path.clone())
                });
                let is_current = session.key_for_path(path) == current_key.as_ref();
                (title, is_current)
            })
            .collect();
        let state_text = if state.paused {
            "Paused"
        } else if state.path.is_some() {
            "Playing"
        } else {
            "Starting"
        };
        let detail = self.music_detail(session);

        let show_queue = queue.len() > 1 && content.width >= 44;
        let queue_width = if show_queue {
            (content.width * 2 / 5)
                .clamp(24, 48)
                .min(content.width.saturating_sub(20))
        } else {
            0
        };
        let left_width = content.width.saturating_sub(queue_width);
        let left = Rect::new(content.x, content.y, left_width, content.height);
        let left_block = Block::default()
            .title(" Now playing ")
            .borders(Borders::ALL)
            .border_type(BorderType::Double)
            .border_style(Style::default().fg(Color::Yellow));
        let left_inner = left_block.inner(left);
        frame.render_widget(left_block, left);
        if left_inner.width == 0 || left_inner.height == 0 {
            return;
        }

        let detail_height = left_inner.height.min(2);
        let thumb_height = left_inner.height.saturating_sub(detail_height);
        let thumb_area = Rect::new(left_inner.x, left_inner.y, left_inner.width, thumb_height);
        if thumb_height > 0 {
            if let Some(key) = current_key.as_deref() {
                if let Some(cached) = self.thumbs.get_mut(key) {
                    let font = self.picker.font_size();
                    let fitted =
                        fit_content_rect(thumb_area, cached.aspect, font.width, font.height);
                    if fitted.width > 0 && fitted.height > 0 {
                        let image = StatefulImage::<StatefulProtocol>::default()
                            .resize(Resize::Scale(None));
                        frame.render_stateful_widget(image, fitted, &mut cached.proto);
                    }
                } else {
                    frame.render_widget(
                        Paragraph::new("[no thumbnail]")
                            .style(Style::default().fg(Color::DarkGray)),
                        thumb_area,
                    );
                }
            }
        }
        if detail_height > 0 {
            let detail_area = Rect::new(
                left_inner.x,
                left_inner.y + left_inner.height - detail_height,
                left_inner.width,
                detail_height,
            );
            let mut lines = vec![Line::from(Span::styled(
                current_title,
                Style::default()
                    .fg(Color::Cyan)
                    .add_modifier(Modifier::BOLD),
            ))];
            if detail_height > 1 {
                let state_detail = if detail.is_empty() {
                    state_text.to_string()
                } else {
                    format!("{state_text} | {detail}")
                };
                lines.push(Line::from(Span::styled(
                    state_detail,
                    Style::default().fg(Color::Gray),
                )));
            }
            frame.render_widget(Paragraph::new(lines), detail_area);
        }

        if show_queue {
            let queue_rect = Rect::new(
                content.x + left_width,
                content.y,
                queue_width,
                content.height,
            );
            let queue_block = Block::default()
                .title(" Queue ")
                .borders(Borders::ALL)
                .border_type(BorderType::Double)
                .border_style(Style::default().fg(Color::Cyan));
            let queue_inner = queue_block.inner(queue_rect);
            frame.render_widget(queue_block, queue_rect);
            if queue_inner.width == 0 || queue_inner.height == 0 {
                return;
            }
            let current_index = queue
                .iter()
                .position(|(_, is_current)| *is_current)
                .unwrap_or(0);
            let height = queue_inner.height as usize;
            let start = current_index
                .saturating_sub(height / 2)
                .min(queue.len().saturating_sub(height));
            let lines: Vec<Line<'static>> = queue
                .iter()
                .enumerate()
                .skip(start)
                .take(height)
                .map(|(index, (title, is_current))| {
                    let label = format!(
                        "{} {}. {}",
                        if *is_current { ">" } else { " " },
                        index + 1,
                        title
                    );
                    let style = if *is_current {
                        Style::default()
                            .fg(Color::Yellow)
                            .add_modifier(Modifier::BOLD)
                    } else {
                        Style::default().fg(Color::White)
                    };
                    Line::from(Span::styled(label, style))
                })
                .collect();
            frame.render_widget(Paragraph::new(lines), queue_inner);
        }
    }

    fn draw_top(&self, frame: &mut Frame, area: Rect) {
        if self.music_mode && self.music_big_view {
            return;
        }
        if TOP_HEIGHT.min(area.height) == 0 {
            return;
        }
        let overlay_text = if self.overlay_names {
            if self.music_mode && self.music_big_view {
                self.music
                    .as_ref()
                    .and_then(|session| session.display_key())
                    .and_then(|key| self.lib.get_video(key).ok().flatten())
                    .map(|video| video_summary_text(&video))
                    .unwrap_or_else(|| "Music view".to_string())
            } else {
                match self.items.get(self.current) {
                    Some(video) => video_summary_text(video),
                    None => "No videos".to_string(),
                }
            }
        } else {
            String::new()
        };
        let rect = Rect::new(area.x, area.y, area.width, 1);
        frame.render_widget(
            Paragraph::new(Span::styled(overlay_text, Style::default().fg(Color::Cyan))),
            rect,
        );
    }

    fn draw_bottom(&self, frame: &mut Frame, area: Rect) {
        let music_big_view = self.music_mode && self.music_big_view;
        let bottom_height = if music_big_view {
            1.min(area.height)
        } else {
            BOTTOM_HEIGHT.min(area.height)
        };
        let top = area.y + area.height - bottom_height;
        let row = |index: u16| -> Option<Rect> {
            if index < bottom_height {
                Some(Rect::new(area.x, top + index, area.width, 1))
            } else {
                None
            }
        };

        if !music_big_view && let Some(rect) = row(0) {
            let status = if self.scan_rx.is_some() {
                if self.status == "Scan already running" {
                    self.status.clone()
                } else {
                    format!("Scanning {}...", self.config.videos_root.display())
                }
            } else if self.clipboard_rx.is_some()
                || self.import_rx.is_some()
                || self.download_rx.is_some()
            {
                self.status.clone()
            } else if let Some((notice, until)) = &self.status_notice {
                if self.status == *notice && Instant::now() < *until {
                    notice.clone()
                } else {
                    self.music_status_line()
                        .unwrap_or_else(|| self.status.clone())
                }
            } else {
                self.music_status_line()
                    .unwrap_or_else(|| self.status.clone())
            };
            if !status.is_empty() {
                frame.render_widget(
                    Paragraph::new(Span::styled(status, Style::default().fg(Color::Yellow))),
                    rect,
                );
            }
        }
        if let Some(rect) = row(if music_big_view { 0 } else { 1 }) {
            let position = if self.items.is_empty() {
                "0/0".to_string()
            } else {
                format!("{}/{}", self.current + 1, self.items.len())
            };
            let mut line = format!(
                "[{position}] marked {} | {}px | sort: newest | root: {}",
                self.marked.len(),
                self.thumb_size,
                self.config.videos_root.display()
            );
            if !self.query.trim().is_empty() {
                line.push_str(&format!(" | folder: {}", self.query.trim()));
            }
            frame.render_widget(
                Paragraph::new(Span::styled(line, Style::default().fg(Color::Gray))),
                rect,
            );
        }
    }

    fn draw_popup(
        frame: &mut Frame,
        area: Rect,
        title: &str,
        lines: Vec<Line<'static>>,
        preferred_width: u16,
    ) {
        let max_w = area.width.saturating_sub(2).max(1).min(area.width);
        let max_h = area.height.saturating_sub(2).max(1).min(area.height);
        let width = max_w
            .min(preferred_width)
            .max(area.width.min(40))
            .min(area.width);
        let desired_h = (lines.len() as u16).saturating_add(2);
        let height = desired_h
            .min(max_h)
            .max(area.height.min(10))
            .min(area.height);
        let popup = Rect::new(
            area.x + (area.width - width) / 2,
            area.y + (area.height - height) / 2,
            width,
            height,
        );

        frame.render_widget(Clear, popup);
        let block = Block::default()
            .title(format!(" {title} "))
            .borders(Borders::ALL)
            .border_type(BorderType::Double)
            .border_style(Style::default().fg(Color::Yellow))
            .style(Style::default().bg(Color::Black).fg(Color::White));
        let inner = block.inner(popup);
        frame.render_widget(block, popup);
        if inner.width == 0 || inner.height == 0 {
            return;
        }
        let paragraph = Paragraph::new(lines)
            .wrap(Wrap { trim: false })
            .style(Style::default().bg(Color::Black).fg(Color::White));
        frame.render_widget(paragraph, inner);
    }

    fn draw_info(&self, frame: &mut Frame, area: Rect) {
        Self::draw_popup(frame, area, "Video details", self.info_lines(), 72);
    }

    fn draw_help(&self, frame: &mut Frame, area: Rect) {
        let lines: Vec<Line<'static>> = vec![
            Line::from("Movement      h/j/k/l or arrow keys"),
            Line::from("Mark          Space toggle, Shift+Space/A select all"),
            Line::from("Play          Enter selected/marked, Shift+Enter separate mpv"),
            Line::from("Music mode    m toggle, Enter play selection as audio"),
            Line::from(
                "Music keys    p pause, Shift+p close mpv, 0/9 volume, Shift+arrows queue, Shift+h/l seek 5s",
            ),
            Line::from("Music view    Tab big now-playing view and playlist queue"),
            Line::from("Folders       / fuzzy-find folders, Shift+m move/assign to folder"),
            Line::from("URL import    Shift+i clipboard history URLs or URL list"),
            Line::from("Download      Shift+u selected/current online video"),
            Line::from("Browser       Alt+Enter open URL in Firefox"),
            Line::from("Details       i video information"),
            Line::from("Size          + / - thumbnail size"),
            Line::from("Scan          s rescan videos folder"),
            Line::from("Overlay       Alt+t cycle title overlay"),
            Line::from("Hide          d hide for this session"),
            Line::from("Help          ? this help"),
            Line::from("Quit          q or Esc, Ctrl+C"),
            Line::from(""),
            Line::from(Span::styled(
                "Esc/q/?: close",
                Style::default().fg(Color::DarkGray),
            )),
        ];
        Self::draw_popup(frame, area, "Help", lines, 74);
    }

    fn draw_search(&self, frame: &mut Frame, area: Rect) {
        let entries = self.folder_finder_entries();
        let selected = if entries.is_empty() {
            0
        } else {
            self.folder_index.min(entries.len() - 1)
        };
        let input = Line::from(vec![
            Span::styled("> ", Style::default().fg(Color::Yellow)),
            Span::raw(self.search_input.clone()),
            Span::styled("_", Style::default().fg(Color::Yellow)),
        ]);
        let mut lines: Vec<Line<'static>> = vec![input, Line::from("")];
        if entries.is_empty() {
            lines.push(Line::from(Span::styled(
                "No matching folders",
                Style::default().fg(Color::Gray),
            )));
        } else {
            let all_option = usize::from(self.search_input.trim().is_empty());
            lines.push(Line::from(Span::styled(
                format!("{} folder(s)", entries.len().saturating_sub(all_option)),
                Style::default().fg(Color::Gray),
            )));
            let window = 10usize;
            let start = selected
                .saturating_sub(window / 2)
                .min(entries.len().saturating_sub(window));
            let end = (start + window).min(entries.len());
            for (index, entry) in entries.iter().enumerate().take(end).skip(start) {
                let label = if entry.is_empty() {
                    "(all folders)".to_string()
                } else {
                    entry.clone()
                };
                let text = if index == selected {
                    format!("> {label}")
                } else {
                    format!("  {label}")
                };
                let style = if index == selected {
                    Style::default()
                        .fg(Color::Yellow)
                        .add_modifier(Modifier::BOLD)
                } else {
                    Style::default().fg(Color::White)
                };
                lines.push(Line::from(Span::styled(text, style)));
            }
        }
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "Enter: show folder  Esc: cancel  Up/Down: select  Ctrl+U: clear",
            Style::default().fg(Color::DarkGray),
        )));
        Self::draw_popup(frame, area, "Folders", lines, 72);
    }

    fn draw_move_folder(&self, frame: &mut Frame, area: Rect) {
        let entries = self.move_folder_entries();
        let selected = if entries.is_empty() {
            0
        } else {
            self.move_folder_index.min(entries.len() - 1)
        };
        let mut lines: Vec<Line<'static>> = vec![
            Line::from(format!(
                "Moving {} video(s); destination is relative to {}",
                self.move_folder_targets.len(),
                self.config.videos_root.display()
            )),
            Line::from(""),
            Line::from(vec![
                Span::styled("Move to: ", Style::default().fg(Color::Yellow)),
                Span::raw(self.move_folder_input.clone()),
                Span::styled("_", Style::default().fg(Color::Yellow)),
            ]),
            Line::from(""),
        ];
        if let Err(error) = parse_folder_path(self.move_folder_input.trim()) {
            lines.push(Line::from(Span::styled(
                format!("Invalid folder: {error}"),
                Style::default().fg(Color::Red),
            )));
        } else if entries.is_empty() {
            lines.push(Line::from(Span::styled(
                "No matching folders; type a new relative folder path",
                Style::default().fg(Color::Gray),
            )));
        } else {
            let window = 12usize;
            let start = selected
                .saturating_sub(window / 2)
                .min(entries.len().saturating_sub(window));
            let end = (start + window).min(entries.len());
            for (index, entry) in entries.iter().enumerate().take(end).skip(start) {
                let text = if index == selected {
                    format!("> {}", entry.label)
                } else {
                    format!("  {}", entry.label)
                };
                let style = if index == selected {
                    Style::default()
                        .fg(Color::Yellow)
                        .add_modifier(Modifier::BOLD)
                } else {
                    Style::default().fg(Color::White)
                };
                lines.push(Line::from(Span::styled(text, style)));
            }
        }
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "Enter: move/assign  Esc: cancel  Up/Down: select  Ctrl+U: clear",
            Style::default().fg(Color::DarkGray),
        )));
        Self::draw_popup(frame, area, "Move to folder", lines, 88);
    }

    fn draw_online_menu(&self, frame: &mut Frame, area: Rect) {
        let entries = [
            "Clipboard history URLs (multi-select)",
            "Paste URL list (multiline)",
        ];
        let mut lines: Vec<Line<'static>> = vec![Line::from("")];
        for (index, entry) in entries.iter().enumerate() {
            let selected = index == self.online_menu_index.min(entries.len() - 1);
            let text = format!("{} {entry}", if selected { ">" } else { " " });
            let style = if selected {
                Style::default()
                    .fg(Color::Yellow)
                    .add_modifier(Modifier::BOLD)
            } else {
                Style::default().fg(Color::White)
            };
            lines.push(Line::from(Span::styled(text, style)));
        }
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "Enter: choose  Up/Down: select  Esc: cancel",
            Style::default().fg(Color::DarkGray),
        )));
        Self::draw_popup(frame, area, "Import online URL", lines, 72);
    }

    fn draw_url_picker(&self, frame: &mut Frame, area: Rect) {
        let Some(picker) = self.online_url_picker.as_ref() else {
            return;
        };
        let filtered = picker.filtered();
        let selected = if filtered.is_empty() {
            0
        } else {
            picker.index.min(filtered.len() - 1)
        };
        let input = Line::from(vec![
            Span::styled("Filter: ", Style::default().fg(Color::Yellow)),
            Span::raw(picker.query.clone()),
            Span::styled("_", Style::default().fg(Color::Yellow)),
        ]);
        let mut lines: Vec<Line<'static>> = vec![input, Line::from("")];
        if filtered.is_empty() {
            lines.push(Line::from(Span::styled(
                "No matching clipboard URLs",
                Style::default().fg(Color::Gray),
            )));
        } else {
            lines.push(Line::from(Span::styled(
                format!(
                    "{} matching URL(s) | {} marked",
                    filtered.len(),
                    picker.marked.len()
                ),
                Style::default().fg(Color::Gray),
            )));
            let window = 12usize;
            let start = selected
                .saturating_sub(window / 2)
                .min(filtered.len().saturating_sub(window));
            let end = (start + window).min(filtered.len());
            for (position, global_index) in filtered.iter().enumerate().take(end).skip(start) {
                let is_current = position == selected;
                let is_marked = picker.marked.contains(global_index);
                let marker = if is_current { ">" } else { " " };
                let check = if is_marked { "[x]" } else { "[ ]" };
                let url = shorten_for_display(&picker.urls[*global_index], 96);
                let style = if is_current {
                    Style::default()
                        .fg(Color::Yellow)
                        .add_modifier(Modifier::BOLD)
                } else if is_marked {
                    Style::default().fg(Color::Magenta)
                } else {
                    Style::default().fg(Color::White)
                };
                lines.push(Line::from(Span::styled(
                    format!("{marker} {check} {url}"),
                    style,
                )));
            }
        }
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "Space: mark  Enter: import current/marked  Ctrl+A: mark shown  Esc: cancel",
            Style::default().fg(Color::DarkGray),
        )));
        Self::draw_popup(frame, area, "Clipboard URLs", lines, 108);
    }

    fn draw_url_list(&self, frame: &mut Frame, area: Rect) {
        let mut lines: Vec<Line<'static>> = vec![
            Line::from(Span::styled(
                "One URL per line; lines beginning with # are ignored.",
                Style::default().fg(Color::Gray),
            )),
            Line::from(""),
        ];
        let raw_lines: Vec<&str> = self.url_list_input.split('\n').collect();
        let total = raw_lines.len();
        let start = total.saturating_sub(18);
        for (offset, line) in raw_lines.iter().enumerate().skip(start) {
            if offset + 1 == total {
                lines.push(Line::from(format!("{line}_")));
            } else {
                lines.push(Line::from((*line).to_string()));
            }
        }
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "Ctrl+S or Ctrl+D: import  Enter: new line  Esc: cancel",
            Style::default().fg(Color::DarkGray),
        )));
        Self::draw_popup(frame, area, "Import URLs", lines, 108);
    }

    fn draw_download_popup(&self, frame: &mut Frame, area: Rect) {
        let Some(popup) = self.download_popup.as_ref() else {
            return;
        };
        let qualities: Vec<String> = online::DOWNLOAD_QUALITY_PRESETS
            .iter()
            .enumerate()
            .map(|(index, height)| {
                let label = online::quality_label(*height);
                if index == popup.quality_index {
                    format!("[{label}]")
                } else {
                    label
                }
            })
            .collect();
        let lines: Vec<Line<'static>> = vec![
            Line::from(format!("Selected: {} online video(s)", popup.targets.len())),
            Line::from(""),
            Line::from(format!("Max quality: {}", qualities.join(" | "))),
            Line::from(Span::styled(
                "Use Left/Right or Up/Down to change quality",
                Style::default().fg(Color::Gray),
            )),
            Line::from(""),
            Line::from(vec![
                Span::raw("Destination: "),
                Span::raw(popup.destination.clone()),
                Span::styled("_", Style::default().fg(Color::Yellow)),
            ]),
            Line::from(Span::styled(
                "Blank destination uses each video's assigned folder (or Videos root).",
                Style::default().fg(Color::Gray),
            )),
            Line::from(""),
            Line::from(Span::styled(
                "Enter: download  Esc: cancel  Backspace: edit destination  Ctrl+U: clear destination",
                Style::default().fg(Color::DarkGray),
            )),
        ];
        Self::draw_popup(frame, area, "Download online videos", lines, 108);
    }

    fn info_lines(&self) -> Vec<Line<'static>> {
        let mut lines: Vec<Line> = Vec::new();
        if let Some(video) = self.items.get(self.current) {
            lines.push(Line::from(format!(
                "Title:       {}",
                video.display_title()
            )));
            lines.push(Line::from(format!("Key:         {}", video.key)));
            lines.push(Line::from(format!(
                "URL:         {}",
                video.url.as_deref().unwrap_or("-")
            )));
            lines.push(Line::from(format!(
                "Fingerprint: {}",
                video.fingerprint.as_deref().unwrap_or("-")
            )));
            let source = match video.frame_timestamp {
                Some(timestamp) if video.source == "frame" => {
                    format!("frame @ {timestamp:.2}s")
                }
                _ => video.source.clone(),
            };
            lines.push(Line::from(format!("Source:      {source}")));
            lines.push(Line::from(format!(
                "Duration:    {}",
                video
                    .duration
                    .map(media::format_duration)
                    .unwrap_or_else(|| "-".to_string())
            )));
            let resolution = match (video.width, video.height) {
                (Some(width), Some(height)) => format!("{width}x{height}"),
                _ => "-".to_string(),
            };
            lines.push(Line::from(format!("Resolution:  {resolution}")));
            lines.push(Line::from(format!(
                "Codec:       {}",
                video.codec.as_deref().unwrap_or("-")
            )));
            lines.push(Line::from(format!(
                "Extension:   {}",
                video.ext.as_deref().unwrap_or("-")
            )));
            lines.push(Line::from(format!(
                "Size:        {}",
                video
                    .size
                    .map(|size| format!("{size} bytes"))
                    .unwrap_or_else(|| "-".to_string())
            )));
            lines.push(Line::from(format!(
                "Thumbnail:   {} ({})",
                video.thumb_path.as_deref().unwrap_or("-"),
                video.thumb_checksum.as_deref().unwrap_or("-")
            )));
            lines.push(Line::from(format!("Updated:     {}", video.updated_at)));
            lines.push(Line::from(format!(
                "Folder:      {}",
                video.folder.as_deref().unwrap_or("-")
            )));
            lines.push(Line::from("Locations:"));
            if video.locations.is_empty() {
                lines.push(Line::from("  (none)"));
            }
            for location in &video.locations {
                let marker = if location.is_primary { "*" } else { "-" };
                let state = if Path::new(&location.path).is_file() {
                    ""
                } else {
                    " [missing]"
                };
                lines.push(Line::from(format!("  {marker} {}{state}", location.path)));
            }
        } else {
            lines.push(Line::from("No video selected."));
        }
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "Esc/q/i: close",
            Style::default().fg(Color::DarkGray),
        )));
        lines
    }

    fn handle_key(&mut self, area: Rect, key: KeyEvent) {
        if key.kind == KeyEventKind::Release {
            return;
        }
        let modifiers = key.modifiers;
        let alt = modifiers.contains(KeyModifiers::ALT);
        let shift = modifiers.contains(KeyModifiers::SHIFT);
        let ctrl = modifiers.contains(KeyModifiers::CONTROL);
        if ctrl && !alt && key.code == KeyCode::Char('c') {
            self.should_quit = true;
            return;
        }
        if self.search_open {
            match key.code {
                KeyCode::Esc => self.cancel_folder_finder(),
                KeyCode::Enter => self.commit_folder_finder(),
                KeyCode::Up if !alt && !ctrl => self.move_folder_finder(-1),
                KeyCode::Down if !alt && !ctrl => self.move_folder_finder(1),
                KeyCode::Char('p') if ctrl && !alt => self.move_folder_finder(-1),
                KeyCode::Char('n') if ctrl && !alt => self.move_folder_finder(1),
                KeyCode::Backspace => {
                    self.search_input.pop();
                    self.folder_index = 0;
                }
                KeyCode::Char('u') if ctrl && !alt => {
                    self.search_input.clear();
                    self.folder_index = 0;
                }
                KeyCode::Char(c) if !ctrl && !alt => {
                    self.search_input.push(c);
                    self.folder_index = 0;
                }
                _ => {}
            }
            return;
        }
        if self.move_folder_open {
            match key.code {
                KeyCode::Esc => self.cancel_move_folder(),
                KeyCode::Enter if !alt && !ctrl => self.commit_move_folder(),
                KeyCode::Up if !alt && !ctrl => self.move_folder_cursor(-1),
                KeyCode::Down if !alt && !ctrl => self.move_folder_cursor(1),
                KeyCode::Char('p') if ctrl && !alt => self.move_folder_cursor(-1),
                KeyCode::Char('n') if ctrl && !alt => self.move_folder_cursor(1),
                KeyCode::Backspace => {
                    self.move_folder_input.pop();
                    self.move_folder_index = 0;
                }
                KeyCode::Char('u') | KeyCode::Char('U') if ctrl && !alt => {
                    self.move_folder_input.clear();
                    self.move_folder_index = 0;
                }
                KeyCode::Char(c) if !ctrl && !alt => {
                    self.move_folder_input.push(c);
                    self.move_folder_index = 0;
                }
                _ => {}
            }
            return;
        }
        if self.show_help {
            if matches!(
                key.code,
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('?')
            ) {
                self.show_help = false;
                self.needs_clear = true;
            }
            return;
        }
        if self.show_info {
            if matches!(
                key.code,
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('i') | KeyCode::Char('?')
            ) {
                self.show_info = false;
                self.needs_clear = true;
            }
            return;
        }

        if self.online_menu_open {
            match key.code {
                KeyCode::Up | KeyCode::Char('k') if !alt && !ctrl => {
                    self.online_menu_index = self.online_menu_index.saturating_sub(1);
                }
                KeyCode::Down | KeyCode::Char('j') if !alt && !ctrl => {
                    self.online_menu_index = (self.online_menu_index + 1).min(1);
                }
                KeyCode::Enter | KeyCode::Char(' ') if !alt && !ctrl => {
                    let option = self.online_menu_index.min(1);
                    self.choose_online_menu(option);
                }
                KeyCode::Esc | KeyCode::Char('q') => {
                    self.online_menu_open = false;
                    self.status = "URL import cancelled".to_string();
                    self.needs_clear = true;
                }
                _ => {}
            }
            return;
        }
        if self.online_url_picker.is_some() {
            let mut close = false;
            let mut import_urls: Option<Vec<String>> = None;
            if let Some(picker) = self.online_url_picker.as_mut() {
                match key.code {
                    KeyCode::Esc => close = true,
                    KeyCode::Enter if !alt && !ctrl => {
                        let filtered = picker.filtered();
                        let selected: Vec<usize> = if picker.marked.is_empty() {
                            if filtered.is_empty() {
                                Vec::new()
                            } else {
                                vec![filtered[picker.index.min(filtered.len() - 1)]]
                            }
                        } else {
                            let mut indices: Vec<usize> = picker.marked.iter().copied().collect();
                            indices.sort_unstable();
                            indices
                        };
                        if !selected.is_empty() {
                            import_urls = Some(
                                selected
                                    .into_iter()
                                    .filter_map(|index| picker.urls.get(index).cloned())
                                    .collect(),
                            );
                        }
                    }
                    KeyCode::Up if !alt && !ctrl => {
                        let count = picker.filtered().len();
                        picker.move_cursor(-1, count);
                    }
                    KeyCode::Down if !alt && !ctrl => {
                        let count = picker.filtered().len();
                        picker.move_cursor(1, count);
                    }
                    KeyCode::Char('p') if ctrl && !alt => {
                        let count = picker.filtered().len();
                        picker.move_cursor(-1, count);
                    }
                    KeyCode::Char('n') if ctrl && !alt => {
                        let count = picker.filtered().len();
                        picker.move_cursor(1, count);
                    }
                    KeyCode::Char(' ') if !alt && !ctrl => {
                        let filtered = picker.filtered();
                        if !filtered.is_empty() {
                            let index = filtered[picker.index.min(filtered.len() - 1)];
                            if !picker.marked.insert(index) {
                                picker.marked.remove(&index);
                            }
                        }
                    }
                    KeyCode::Char('a') | KeyCode::Char('A') if ctrl && !alt => {
                        for index in picker.filtered() {
                            picker.marked.insert(index);
                        }
                    }
                    KeyCode::Backspace => {
                        picker.query.pop();
                        picker.index = 0;
                    }
                    KeyCode::Char('u') | KeyCode::Char('U') if ctrl && !alt => {
                        picker.query.clear();
                        picker.index = 0;
                    }
                    KeyCode::Char(c) if !ctrl && !alt => {
                        picker.query.push(c);
                        picker.index = 0;
                    }
                    _ => {}
                }
            }
            if close {
                self.online_url_picker = None;
                self.status = "URL selection cancelled".to_string();
                self.needs_clear = true;
            } else if let Some(urls) = import_urls {
                self.online_url_picker = None;
                self.needs_clear = true;
                self.start_online_import(urls);
            }
            return;
        }
        if self.url_list_open {
            match key.code {
                KeyCode::Esc => {
                    self.url_list_open = false;
                    self.status = "URL import cancelled".to_string();
                    self.needs_clear = true;
                }
                KeyCode::Enter if !alt && !ctrl => {
                    self.url_list_input.push('\n');
                }
                KeyCode::Char('s') | KeyCode::Char('S') if ctrl && !alt => {
                    self.submit_url_list();
                }
                KeyCode::Char('d') | KeyCode::Char('D') if ctrl && !alt => {
                    self.submit_url_list();
                }
                KeyCode::Char('u') | KeyCode::Char('U') if ctrl && !alt => {
                    self.url_list_input.clear();
                }
                KeyCode::Backspace => {
                    self.url_list_input.pop();
                }
                KeyCode::Char(c) if !ctrl && !alt => {
                    self.url_list_input.push(c);
                }
                _ => {}
            }
            return;
        }
        if self.download_popup.is_some() {
            let mut submit = false;
            let mut cancel = false;
            if let Some(popup) = self.download_popup.as_mut() {
                let quality_count = online::DOWNLOAD_QUALITY_PRESETS.len();
                match key.code {
                    KeyCode::Esc => cancel = true,
                    KeyCode::Enter if !alt && !ctrl => submit = true,
                    KeyCode::Left | KeyCode::Up if !alt && !ctrl => {
                        popup.quality_index =
                            (popup.quality_index + quality_count - 1) % quality_count;
                    }
                    KeyCode::Right | KeyCode::Down | KeyCode::Tab if !alt && !ctrl => {
                        popup.quality_index = (popup.quality_index + 1) % quality_count;
                    }
                    KeyCode::Backspace => {
                        popup.destination.pop();
                    }
                    KeyCode::Char('u') | KeyCode::Char('U') if ctrl && !alt => {
                        popup.destination.clear();
                    }
                    KeyCode::Char(c) if !ctrl && !alt => {
                        popup.destination.push(c);
                    }
                    _ => {}
                }
            }
            if cancel {
                self.download_popup = None;
                self.status = "Download cancelled".to_string();
                self.needs_clear = true;
            } else if submit {
                if let Some(popup) = self.download_popup.take() {
                    self.needs_clear = true;
                    self.start_downloads(popup);
                }
            }
            return;
        }

        if self.music_mode {
            match key.code {
                KeyCode::Tab if !alt && !ctrl => {
                    self.music_big_view = !self.music_big_view;
                    self.status = if self.music_big_view {
                        "Music view: Tab returns to gallery".to_string()
                    } else {
                        "Music mode: gallery view".to_string()
                    };
                    self.needs_clear = true;
                    return;
                }
                KeyCode::Enter if !alt && !ctrl => {
                    self.start_music();
                    return;
                }
                KeyCode::Char('P') if !alt && !ctrl => {
                    self.stop_music();
                    return;
                }
                KeyCode::Char('p') if shift && !alt && !ctrl => {
                    self.stop_music();
                    return;
                }
                KeyCode::Char('p') if !alt && !ctrl => {
                    self.music_toggle_pause();
                    return;
                }
                KeyCode::Char('0') if !alt && !ctrl => {
                    self.music_volume(5);
                    return;
                }
                KeyCode::Char('9') if !alt && !ctrl => {
                    self.music_volume(-5);
                    return;
                }
                KeyCode::Char('h') | KeyCode::Char('H') if shift && !alt && !ctrl => {
                    self.music_seek(-5.0);
                    return;
                }
                KeyCode::Char('l') | KeyCode::Char('L') if shift && !alt && !ctrl => {
                    self.music_seek(5.0);
                    return;
                }
                KeyCode::Left if shift && !alt && !ctrl => {
                    self.music_previous();
                    return;
                }
                KeyCode::Right if shift && !alt && !ctrl => {
                    self.music_next();
                    return;
                }
                KeyCode::Up if shift && !alt && !ctrl => {
                    self.music_move(-1);
                    return;
                }
                KeyCode::Down if shift && !alt && !ctrl => {
                    self.music_move(1);
                    return;
                }
                _ => {}
            }
        }

        match key.code {
            KeyCode::Char(c) if alt && !ctrl => {
                if c.eq_ignore_ascii_case(&'t') {
                    self.cycle_overlay();
                }
            }
            KeyCode::Char('i') | KeyCode::Char('I') if shift && !alt && !ctrl => {
                self.open_online_menu();
            }
            KeyCode::Char('u') | KeyCode::Char('U') if shift && !alt && !ctrl => {
                self.open_download_popup();
            }
            KeyCode::Char('m') | KeyCode::Char('M') if shift && !alt && !ctrl => {
                self.open_move_folder();
            }
            KeyCode::Char(' ') if !alt && !ctrl => {
                if shift {
                    self.toggle_all();
                } else {
                    self.toggle_mark();
                }
            }
            KeyCode::Char(c) if !alt && !ctrl => match c {
                'h' => self.move_left(area),
                'j' => self.move_down(area),
                'k' => self.move_up(area),
                'l' => self.move_right(area),
                'A' => self.toggle_all(),
                '+' | '=' => self.change_size(self.config.thumb_step as i32),
                '-' => self.change_size(-(self.config.thumb_step as i32)),
                's' => self.start_scan(),
                'I' => self.open_online_menu(),
                'U' => self.open_download_popup(),
                'M' => self.open_move_folder(),
                'i' => self.open_info(),
                '?' => self.open_help(),
                '/' => self.open_search(),
                'm' => self.toggle_music_mode(),
                'd' => self.hide_current(),
                'q' => self.should_quit = true,
                _ => {}
            },
            KeyCode::Left => self.move_left(area),
            KeyCode::Right => self.move_right(area),
            KeyCode::Up => self.move_up(area),
            KeyCode::Down => self.move_down(area),
            KeyCode::Enter => {
                if alt {
                    self.open_current_in_browser();
                } else if shift {
                    self.play(true);
                } else {
                    self.play(false);
                }
            }
            KeyCode::Esc => self.should_quit = true,
            _ => {}
        }
    }

    fn move_left(&mut self, area: Rect) {
        if self.items.is_empty() {
            return;
        }
        let cols = self.metrics(area).cols;
        if self.current % cols > 0 {
            self.current -= 1;
        }
    }

    fn move_right(&mut self, area: Rect) {
        if self.items.is_empty() {
            return;
        }
        let cols = self.metrics(area).cols;
        if self.current % cols + 1 < cols && self.current + 1 < self.items.len() {
            self.current += 1;
        }
    }

    fn move_up(&mut self, area: Rect) {
        let cols = self.metrics(area).cols;
        if self.current >= cols {
            self.current -= cols;
        }
    }

    fn move_down(&mut self, area: Rect) {
        let cols = self.metrics(area).cols;
        if self.current + cols < self.items.len() {
            self.current += cols;
        }
    }

    fn change_size(&mut self, delta: i32) {
        let min = self.config.min_thumb_size;
        let new_size = if delta >= 0 {
            self.thumb_size.saturating_add(delta as u16)
        } else {
            self.thumb_size.saturating_sub((-delta) as u16).max(min)
        }
        .max(min);
        if new_size != self.thumb_size {
            self.thumb_size = new_size;
            self.needs_clear = true;
            self.status = format!("Thumbnail size: {}px", self.thumb_size);
        }
    }

    fn toggle_mark(&mut self) {
        let Some(video) = self.items.get(self.current) else {
            return;
        };
        let key = video.key.clone();
        if self.marked.contains(&key) {
            self.marked.remove(&key);
        } else {
            self.marked.insert(key);
        }
    }

    fn toggle_all(&mut self) {
        if self.items.is_empty() {
            return;
        }
        if !self.marked.is_empty() {
            self.marked.clear();
            self.status = "Selection cleared".to_string();
        } else {
            for video in &self.items {
                self.marked.insert(video.key.clone());
            }
            self.status = format!("Selected all {} visible video(s)", self.items.len());
        }
    }

    fn cycle_overlay(&mut self) {
        self.overlay_names = !self.overlay_names;
        self.status = format!(
            "Overlay: {}",
            if self.overlay_names { "names" } else { "off" }
        );
    }

    fn open_info(&mut self) {
        if self.items.is_empty() {
            self.status = "No video selected".to_string();
            return;
        }
        self.overlay_names = true;
        self.show_info = true;
        self.needs_clear = true;
    }

    fn open_current_in_browser(&mut self) {
        let Some(video) = self.items.get(self.current).cloned() else {
            self.status = "No video selected".to_string();
            return;
        };
        let Some(url) = video
            .url
            .as_deref()
            .map(str::trim)
            .filter(|url| !url.is_empty())
        else {
            self.status = format!("No URL for {}", video.display_title());
            return;
        };
        let spawn = |program: &str| -> std::io::Result<Child> {
            Command::new(program)
                .arg(url)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
        };
        match spawn("firefox") {
            Ok(_) => {
                self.status = format!("Opened in Firefox: {}", video.display_title());
            }
            Err(firefox_error) => match spawn("xdg-open") {
                Ok(_) => {
                    self.status = format!("Opened in default browser: {}", video.display_title());
                }
                Err(error) => {
                    self.status =
                        format!("Failed to open browser: {error} (firefox: {firefox_error})");
                }
            },
        }
    }

    fn open_help(&mut self) {
        self.show_help = true;
        self.needs_clear = true;
    }

    fn folder_finder_entries(&self) -> Vec<String> {
        let needle = self.search_input.trim().to_lowercase();
        if needle.is_empty() {
            let mut entries = vec![String::new()];
            entries.extend(self.folders.iter().cloned());
            return entries;
        }
        self.folders
            .iter()
            .filter(|folder| fuzzy_match(folder, &needle))
            .cloned()
            .collect()
    }

    fn open_search(&mut self) {
        self.search_input.clear();
        self.folder_index = if self.query.trim().is_empty() {
            0
        } else {
            self.folders
                .iter()
                .position(|folder| folder.eq_ignore_ascii_case(self.query.trim()))
                .map(|index| index + 1)
                .unwrap_or(0)
        };
        self.search_open = true;
        self.needs_clear = true;
    }

    fn move_folder_finder(&mut self, delta: isize) {
        let entries = self.folder_finder_entries();
        if entries.is_empty() {
            self.folder_index = 0;
            return;
        }
        let last = entries.len() - 1;
        let current = self.folder_index.min(last) as isize;
        self.folder_index = (current + delta).clamp(0, last as isize) as usize;
    }

    fn cancel_folder_finder(&mut self) {
        self.search_open = false;
        self.search_input.clear();
        self.folder_index = 0;
        self.needs_clear = true;
    }

    fn commit_folder_finder(&mut self) {
        let entries = self.folder_finder_entries();
        if entries.is_empty() {
            self.status = "No folders match".to_string();
            return;
        }
        let selected = entries[self.folder_index.min(entries.len() - 1)].clone();
        self.search_open = false;
        self.search_input.clear();
        self.folder_index = 0;
        self.query = selected;
        self.current = 0;
        self.top_row = 0;
        self.needs_clear = true;
        match self.refresh() {
            Ok(()) => {
                let folder = self.query.trim();
                self.status = if folder.is_empty() {
                    format!("Showing all {} video(s)", self.items.len())
                } else {
                    format!("Folder \"{folder}\": {} video(s)", self.items.len())
                };
            }
            Err(error) => {
                self.status = format!("Refresh failed: {error:#}");
            }
        }
    }

    fn hide_current(&mut self) {
        let Some(video) = self.items.get(self.current).cloned() else {
            self.status = "No video to hide".to_string();
            return;
        };
        self.hidden.insert(video.key.clone());
        self.marked.remove(&video.key);
        self.thumbs.remove(&video.key);
        self.failed_thumbs.remove(&video.key);
        self.status = format!("Hidden for this session: {}", video.display_title());
        if let Err(error) = self.refresh() {
            self.status = format!("Refresh failed: {error:#}");
        }
        self.needs_clear = true;
    }

    fn play(&mut self, separate: bool) {
        let targets: Vec<Video> = if self.marked.is_empty() {
            self.items.get(self.current).cloned().into_iter().collect()
        } else {
            self.items
                .iter()
                .filter(|video| self.marked.contains(&video.key))
                .cloned()
                .collect()
        };
        if targets.is_empty() {
            self.status = "Nothing to play".to_string();
            return;
        }

        let mut entries: Vec<(String, String)> = Vec::new();
        let mut missing = 0usize;
        let mut online_count = 0usize;
        for video in &targets {
            if let Some(path) = video.existing_local_path() {
                entries.push((video.key.clone(), path.to_string()));
            } else if let Some(url) = video
                .url
                .as_deref()
                .map(str::trim)
                .filter(|url| !url.is_empty())
            {
                entries.push((video.key.clone(), url.to_string()));
                online_count += 1;
            } else {
                missing += 1;
            }
        }
        if entries.is_empty() {
            self.status = "No local file or URL to play".to_string();
            return;
        }
        let paths: Vec<String> = entries.iter().map(|(_, path)| path.clone()).collect();
        let ytdl_format = online::playback_format_selector(self.config.max_playback_height);

        let spawn = |arguments: &[String]| -> std::io::Result<Child> {
            let mut command = Command::new("mpv");
            command
                .arg("--no-terminal")
                .arg("--ytdl=yes")
                .arg(format!("--ytdl-format={ytdl_format}"))
                .arg("--");
            for argument in arguments {
                command.arg(argument);
            }
            command
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
        };

        let mut launched = 0usize;
        let mut last_error = None;
        if separate {
            for (key, path) in &entries {
                match spawn(std::slice::from_ref(path)) {
                    Ok(child) => {
                        self.players.push(Player {
                            child,
                            keys: vec![key.clone()],
                        });
                        launched += 1;
                    }
                    Err(error) => last_error = Some(error),
                }
            }
            if launched > 0 {
                self.status = format!("Launched {launched} separate mpv player(s)");
                if online_count > 0 {
                    self.status.push_str(&format!(
                        " (online max {})",
                        online::quality_label(
                            (self.config.max_playback_height > 0)
                                .then_some(self.config.max_playback_height)
                        )
                    ));
                }
            }
        } else {
            match spawn(&paths) {
                Ok(child) => {
                    self.players.push(Player {
                        child,
                        keys: entries
                            .iter()
                            .map(|(key, _)| key.clone())
                            .collect::<Vec<_>>(),
                    });
                    launched = 1;
                    self.status = format!("Playing {} video(s) in mpv", paths.len());
                    if online_count > 0 {
                        self.status.push_str(&format!(
                            " (online max {})",
                            online::quality_label(
                                (self.config.max_playback_height > 0)
                                    .then_some(self.config.max_playback_height)
                            )
                        ));
                    }
                }
                Err(error) => last_error = Some(error),
            }
        }

        if launched == 0 {
            if let Some(error) = last_error {
                self.status = format!("Failed to start mpv: {error}");
            }
        } else if missing > 0 {
            self.status
                .push_str(&format!(" ({missing} skipped: no local file or URL)"));
        }
    }

    fn attach_existing_music(&mut self) -> Result<bool> {
        if self.music.is_some() {
            return Ok(true);
        }
        let socket = mpv::socket_path();
        let mut ipc = match MpvIpc::connect(&socket) {
            Ok(ipc) => ipc,
            Err(_) => return Ok(false),
        };
        let playlist = ipc.fetch_playlist()?;
        let state = ipc.state();
        if playlist.is_empty()
            && state.path.is_none()
            && state.playlist_count == 0
            && state.idle_active
        {
            return Ok(false);
        }
        self.music = Some(hydrate_music_session(&self.lib, ipc, None, playlist)?);
        Ok(true)
    }

    fn ensure_music_for_launch(&mut self) -> Result<()> {
        if self.music.is_some() {
            return Ok(());
        }
        if self.attach_existing_music()? {
            return Ok(());
        }
        let socket = mpv::socket_path();
        let ytdl_format = online::playback_format_selector(self.config.max_playback_height);
        let mut child = mpv::spawn_idle(&socket, Some(&ytdl_format))?;
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            if let Ok(ipc) = MpvIpc::connect(&socket) {
                self.music = Some(MusicSession {
                    ipc,
                    child: Some(child),
                    keys_by_path: HashMap::new(),
                    titles_by_path: HashMap::new(),
                    queue: Vec::new(),
                });
                return Ok(());
            }
            if let Ok(Some(status)) = child.try_wait() {
                bail!("mpv exited before its IPC socket was ready ({status})");
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                bail!("mpv IPC socket did not appear at {}", socket.display());
            }
            std::thread::sleep(Duration::from_millis(25));
        }
    }

    fn ensure_existing_music(&mut self) -> bool {
        if self.music.is_some() {
            return true;
        }
        match self.attach_existing_music() {
            Ok(true) => true,
            Ok(false) => {
                self.status = "Music: no active session (press Enter to play)".to_string();
                false
            }
            Err(error) => {
                self.status = format!(
                    "Music: failed to attach to mpv: {}",
                    first_line(&format!("{error:#}"))
                );
                false
            }
        }
    }

    fn drop_music(&mut self) {
        let Some(mut session) = self.music.take() else {
            return;
        };
        if let Some(mut child) = session.child.take() {
            match child.try_wait() {
                Ok(Some(_)) => {}
                Ok(None) => {
                    let _ = child.kill();
                    let _ = child.wait();
                }
                Err(_) => {}
            }
        }
    }

    fn stop_music(&mut self) {
        let Some(mut session) = self.music.take() else {
            self.status = "No music session to stop".to_string();
            return;
        };
        let _ = session.ipc.quit();
        if let Some(mut child) = session.child.take() {
            let deadline = Instant::now() + Duration::from_millis(500);
            loop {
                match child.try_wait() {
                    Ok(Some(_)) => break,
                    Ok(None) if Instant::now() < deadline => {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    _ => {
                        let _ = child.kill();
                        let _ = child.wait();
                        break;
                    }
                }
            }
        }
        self.status = "Music: mpv closed".to_string();
        self.needs_clear = true;
    }

    fn toggle_music_mode(&mut self) {
        self.music_mode = !self.music_mode;
        if self.music_mode {
            let _ = self.attach_existing_music();
        } else {
            self.music_big_view = false;
        }
        self.needs_clear = true;
        self.status = if self.music_mode {
            "Music mode: Enter play, p pause, Shift+p stop, Tab view".to_string()
        } else {
            "Music mode off".to_string()
        };
    }

    fn start_music(&mut self) {
        let targets: Vec<Video> = if self.marked.is_empty() {
            self.items.get(self.current).cloned().into_iter().collect()
        } else {
            self.items
                .iter()
                .filter(|video| self.marked.contains(&video.key))
                .cloned()
                .collect()
        };
        if targets.is_empty() {
            self.status = "Nothing to play as music".to_string();
            return;
        }

        let mut entries: Vec<(String, String, String)> = Vec::new();
        let mut missing = 0usize;
        for video in &targets {
            if let Some(path) = video.existing_local_path() {
                let path = normalize_local_path(path);
                entries.push((video.key.clone(), path, video.display_title()));
            } else if let Some(url) = video
                .url
                .as_deref()
                .map(str::trim)
                .filter(|url| !url.is_empty())
            {
                entries.push((video.key.clone(), url.to_string(), video.display_title()));
            } else {
                missing += 1;
            }
        }
        if entries.is_empty() {
            self.status = "No local file or URL to play as music".to_string();
            return;
        }

        let paths: Vec<String> = entries.iter().map(|(_, path, _)| path.clone()).collect();
        let keys_by_path: HashMap<String, String> = entries
            .iter()
            .map(|(key, path, _)| (path.clone(), key.clone()))
            .collect();
        let titles_by_path: HashMap<String, String> = entries
            .iter()
            .map(|(_, path, title)| (path.clone(), title.clone()))
            .collect();
        if let Err(error) = self.ensure_music_for_launch() {
            self.status = format!("Music failed: {error:#}");
            return;
        }
        let ytdl_format = online::playback_format_selector(self.config.max_playback_height);
        if let Some(session) = self.music.as_mut() {
            if let Err(error) = session.ipc.set_ytdl_format(&ytdl_format) {
                self.drop_music();
                self.status = format!("Music failed: {error:#}");
                return;
            }
        }
        let result = self
            .music
            .as_mut()
            .map(|session| session.ipc.load_playlist(&paths));
        match result {
            Some(Ok(())) => {
                if let Some(session) = self.music.as_mut() {
                    session.keys_by_path = keys_by_path;
                    session.titles_by_path = titles_by_path;
                    session.queue = paths;
                }
                self.status = if missing > 0 {
                    format!("Music: {missing} skipped (no local file or URL)")
                } else {
                    String::new()
                };
                if self.music_big_view {
                    self.needs_clear = true;
                }
            }
            Some(Err(error)) => {
                self.drop_music();
                self.status = format!("Music failed: {error:#}");
            }
            None => {}
        }
    }

    fn music_failed(&mut self, action: &str, error: anyhow::Error) {
        self.drop_music();
        self.status = format!("Music {action} failed: {error:#}");
    }

    fn music_toggle_pause(&mut self) {
        if !self.ensure_existing_music() {
            return;
        }
        let result = self
            .music
            .as_mut()
            .map(|session| session.ipc.toggle_pause());
        if let Some(Err(error)) = result {
            self.music_failed("pause", error);
        }
    }

    fn music_next(&mut self) {
        if !self.ensure_existing_music() {
            return;
        }
        let result = self.music.as_mut().map(|session| session.ipc.next());
        match result {
            Some(Ok(())) => self.status = "Music: next track".to_string(),
            Some(Err(error)) => self.music_failed("next", error),
            None => {}
        }
    }

    fn music_previous(&mut self) {
        if !self.ensure_existing_music() {
            return;
        }
        let result = self.music.as_mut().map(|session| session.ipc.previous());
        match result {
            Some(Ok(())) => self.status = "Music: previous track".to_string(),
            Some(Err(error)) => self.music_failed("previous", error),
            None => {}
        }
    }

    fn music_move(&mut self, delta: i64) {
        if !self.ensure_existing_music() {
            return;
        }
        let old_pos = self
            .music
            .as_ref()
            .map(|session| session.ipc.state().playlist_pos);
        let result = self
            .music
            .as_mut()
            .map(|session| session.ipc.move_track(delta));
        match result {
            Some(Ok(true)) => {
                if let (Some(session), Some(old)) = (self.music.as_mut(), old_pos) {
                    let target = old + delta;
                    if old >= 0
                        && target >= 0
                        && (old as usize) < session.queue.len()
                        && (target as usize) < session.queue.len()
                    {
                        session.queue.swap(old as usize, target as usize);
                    }
                }
                self.status = if delta < 0 {
                    "Music: moved track up in queue".to_string()
                } else {
                    "Music: moved track down in queue".to_string()
                };
            }
            Some(Ok(false)) => self.status = "Music: queue boundary".to_string(),
            Some(Err(error)) => self.music_failed("queue", error),
            None => {}
        }
    }

    fn music_volume(&mut self, delta: i64) {
        if !self.ensure_existing_music() {
            return;
        }
        let result = self
            .music
            .as_mut()
            .map(|session| session.ipc.add_volume(delta));
        match result {
            Some(Ok(())) => self.status = format!("Music: volume {:+}", delta),
            Some(Err(error)) => self.music_failed("volume", error),
            None => {}
        }
    }

    fn music_seek(&mut self, seconds: f64) {
        if !self.ensure_existing_music() {
            return;
        }
        let result = self
            .music
            .as_mut()
            .map(|session| session.ipc.seek_relative(seconds));
        match result {
            Some(Ok(())) => self.status = format!("Music: seek {:+}s", seconds as i64),
            Some(Err(error)) => self.music_failed("seek", error),
            None => {}
        }
    }

    fn poll_music(&mut self) -> bool {
        let mut changed = false;
        let mut lost = false;
        let mut close_status = None;
        let mut pause_changed = None;
        let mut path_changed = false;
        if let Some(session) = self.music.as_mut() {
            let before_paused = session.ipc.state().paused;
            let before_path = session.ipc.state().path.clone();
            match session.ipc.poll() {
                Ok(updated) => changed = updated,
                Err(error) => {
                    lost = true;
                    close_status = Some(format!(
                        "Music stopped: {}",
                        first_line(&format!("{error:#}"))
                    ));
                }
            }
            if session.ipc.state().paused != before_paused {
                pause_changed = Some(session.ipc.state().paused);
            }
            path_changed = session.ipc.state().path != before_path;
            if let Some(child) = session.child.as_mut() {
                match child.try_wait() {
                    Ok(Some(_)) => {
                        session.child = None;
                        if !lost {
                            lost = true;
                            close_status = Some("Music stopped".to_string());
                        }
                    }
                    Ok(None) => {}
                    Err(_) => {}
                }
            }
        }
        if lost {
            self.drop_music();
            if let Some(status) = close_status {
                self.status = status;
            }
            return true;
        }
        if let Some(paused) = pause_changed {
            self.status = if paused {
                "Music: paused".to_string()
            } else {
                "Music: playing".to_string()
            };
            changed = true;
        }
        if path_changed {
            if self.music_mode && self.music_big_view {
                self.needs_clear = true;
            }
            changed = true;
        }
        changed
    }

    fn poll_players(&mut self) -> bool {
        if self.players.is_empty() {
            return false;
        }
        let mut finished = Vec::new();
        for (index, player) in self.players.iter_mut().enumerate() {
            match player.child.try_wait() {
                Ok(Some(_)) => finished.push(index),
                Ok(None) => {}
                Err(_) => finished.push(index),
            }
        }
        if finished.is_empty() {
            return false;
        }
        for index in finished.into_iter().rev() {
            self.players.swap_remove(index);
        }
        true
    }

    fn playing_keys(&self) -> HashSet<String> {
        let mut keys: HashSet<String> = self
            .players
            .iter()
            .flat_map(|player| player.keys.iter().cloned())
            .collect();
        if let Some(session) = &self.music {
            if session.ipc.is_playing() {
                if let Some(path) = session.ipc.state().path.as_deref() {
                    if let Some(key) = session.keys_by_path.get(path) {
                        keys.insert(key.clone());
                    } else {
                        let normalized = normalize_local_path(path);
                        if let Some(key) = session.keys_by_path.get(&normalized) {
                            keys.insert(key.clone());
                        }
                    }
                }
            }
        }
        keys
    }
}

fn video_summary_text(video: &Video) -> String {
    let mut text = video.display_title();
    if let Some(duration) = video.duration {
        text.push_str(&format!(" | {}", media::format_duration(duration)));
    }
    if let (Some(width), Some(height)) = (video.width, video.height) {
        text.push_str(&format!(" | {width}x{height}"));
    }
    if let Some(codec) = video.codec.as_deref() {
        text.push_str(&format!(" | {codec}"));
    }
    text
}

fn normalize_local_path(path: &str) -> String {
    std::fs::canonicalize(path)
        .map(|path| path.to_string_lossy().into_owned())
        .unwrap_or_else(|_| path.to_string())
}

fn summarize_destinations(destinations: &[PathBuf]) -> String {
    let mut unique: Vec<&Path> = Vec::new();
    for destination in destinations {
        let path = destination.as_path();
        if !unique.contains(&path) {
            unique.push(path);
        }
    }
    match unique.as_slice() {
        [] => "-".to_string(),
        [only] => only.display().to_string(),
        many if many.len() <= 3 => many
            .iter()
            .map(|path| path.display().to_string())
            .collect::<Vec<_>>()
            .join(", "),
        many => format!(
            "{} destinations (starting {})",
            many.len(),
            many[0].display()
        ),
    }
}

fn download_destination(config: &Config, folder: Option<&str>) -> PathBuf {
    match folder.map(str::trim).filter(|folder| !folder.is_empty()) {
        Some(folder) => config.videos_root.join(folder.replace('\\', "/")),
        None => config.videos_root.clone(),
    }
}

fn folder_for_download_destination(config: &Config, destination: &Path) -> Option<String> {
    let root =
        std::fs::canonicalize(&config.videos_root).unwrap_or_else(|_| config.videos_root.clone());
    let destination =
        std::fs::canonicalize(destination).unwrap_or_else(|_| destination.to_path_buf());
    let relative = destination.strip_prefix(&root).ok()?;
    let text = relative.to_string_lossy().replace('\\', "/");
    let trimmed = text.trim_matches('/');
    (!trimmed.is_empty()).then(|| trimmed.to_string())
}

fn unique_file_destination(directory: &Path, file_name: &std::ffi::OsStr) -> PathBuf {
    let direct = directory.join(file_name);
    if !direct.exists() {
        return direct;
    }
    let path = Path::new(file_name);
    let stem = path.file_stem().unwrap_or(file_name);
    let extension = path.extension();
    for index in 1u64.. {
        let mut candidate_name = std::ffi::OsString::from(stem);
        candidate_name.push(format!(" ({index})"));
        if let Some(extension) = extension {
            candidate_name.push(".");
            candidate_name.push(extension);
        }
        let candidate = directory.join(candidate_name);
        if !candidate.exists() {
            return candidate;
        }
    }
    unreachable!("unbounded unique filename search")
}

fn move_file(source: &Path, destination: &Path) -> Result<()> {
    match std::fs::rename(source, destination) {
        Ok(()) => Ok(()),
        Err(rename_error) => match std::fs::copy(source, destination) {
            Ok(_) => {
                if let Err(error) = std::fs::remove_file(source) {
                    let _ = std::fs::remove_file(destination);
                    return Err(error)
                        .with_context(|| format!("remove moved source {}", source.display()));
                }
                Ok(())
            }
            Err(_) => Err(rename_error)
                .with_context(|| format!("move {} to {}", source.display(), destination.display())),
        },
    }
}

fn video_folders(video: &Video, videos_root: &Path) -> Vec<String> {
    if video.locations.is_empty() {
        if let Some(folder) = video.folder.as_deref() {
            let folder = folder.trim();
            if !folder.is_empty() {
                return vec![folder.replace('\\', "/")];
            }
        }
        return Vec::new();
    }
    let mut folders: Vec<String> = Vec::new();
    for location in &video.locations {
        let path = Path::new(&location.path);
        let Some(parent) = path.parent() else {
            continue;
        };
        let parent = std::fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
        let Ok(relative) = parent.strip_prefix(videos_root) else {
            continue;
        };
        if relative.as_os_str().is_empty() {
            continue;
        }
        folders.push(relative.to_string_lossy().replace('\\', "/"));
    }
    folders
}

fn add_folder_ancestors(folder: &str, folders: &mut HashSet<String>) {
    let mut current = folder.trim_matches('/');
    while !current.is_empty() {
        folders.insert(current.to_string());
        match current.rfind('/') {
            Some(index) => current = &current[..index],
            None => break,
        }
    }
}

fn video_in_folder(video: &Video, folder_filter: &str, videos_root: &Path) -> bool {
    let filter = folder_filter.trim().trim_matches('/').to_lowercase();
    if filter.is_empty() {
        return true;
    }
    video_folders(video, videos_root).iter().any(|folder| {
        let folder = folder.to_lowercase();
        folder == filter
            || folder
                .strip_prefix(&filter)
                .is_some_and(|rest| rest.starts_with('/'))
    })
}

fn fuzzy_match(candidate: &str, query: &str) -> bool {
    let mut chars = candidate.chars().flat_map(char::to_lowercase);
    query
        .chars()
        .flat_map(char::to_lowercase)
        .all(|needle| chars.any(|character| character == needle))
}

fn border_visual(current: bool, marked: bool, playing: bool) -> (Color, BorderType, bool) {
    if playing {
        return (
            Color::Green,
            if marked {
                BorderType::Double
            } else {
                BorderType::Rounded
            },
            current,
        );
    }
    let border_type = if marked {
        BorderType::Double
    } else if current {
        BorderType::Thick
    } else {
        BorderType::Plain
    };
    let color = if current {
        Color::Yellow
    } else if marked {
        Color::Magenta
    } else {
        Color::DarkGray
    };
    (color, border_type, current)
}

fn fit_content_rect(area: Rect, aspect: f64, font_w: u16, font_h: u16) -> Rect {
    if area.width == 0 || area.height == 0 {
        return Rect::new(area.x, area.y, 0, 0);
    }
    let aspect = if aspect.is_finite() && aspect > 0.0 {
        aspect
    } else {
        16.0 / 9.0
    };
    let fw = font_w.max(1) as f64;
    let fh = font_h.max(1) as f64;
    let avail_w_px = area.width as f64 * fw;
    let avail_h_px = area.height as f64 * fh;
    let (w_cells, h_cells) = if avail_w_px / avail_h_px > aspect {
        let h = area.height;
        let w = (h as f64 * fh * aspect / fw).round();
        (w.clamp(1.0, area.width as f64) as u16, h)
    } else {
        let w = area.width;
        let h = (w as f64 * fw / aspect / fh).round();
        (w, h.clamp(1.0, area.height as f64) as u16)
    };
    Rect::new(
        area.x + (area.width - w_cells) / 2,
        area.y + (area.height - h_cells) / 2,
        w_cells,
        h_cells,
    )
}

fn load_thumbnail(
    picker: &Picker,
    path: &Path,
) -> std::result::Result<(StatefulProtocol, f64), String> {
    let reader = image::ImageReader::open(path).map_err(|error| format!("open: {error}"))?;
    let reader = reader
        .with_guessed_format()
        .map_err(|error| format!("format: {error}"))?;
    let image = reader
        .decode()
        .map_err(|error| format!("decode: {error}"))?;
    let aspect = image.width() as f64 / image.height().max(1) as f64;
    Ok((picker.new_resize_protocol(image), aspect))
}

fn first_line(text: &str) -> &str {
    text.lines().next().unwrap_or("").trim()
}

fn shorten_for_display(text: &str, max_chars: usize) -> String {
    if text.chars().count() <= max_chars {
        return text.to_string();
    }
    let mut out: String = text.chars().take(max_chars.saturating_sub(3)).collect();
    out.push_str("...");
    out
}
