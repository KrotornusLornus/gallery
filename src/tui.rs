use crate::config::Config;
use crate::import;
use crate::library::{Library, Video, now_unix, parse_folder_path};
use crate::media;
use crate::mpv::{self, MpvIpc};
use crate::online;
use anyhow::{Context, Result, bail};
use image::DynamicImage;
use ratatui::backend::CrosstermBackend;
use ratatui::crossterm::event::{
    self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers, KeyboardEnhancementFlags,
    PopKeyboardEnhancementFlags, PushKeyboardEnhancementFlags,
};
use ratatui::crossterm::execute;
use ratatui::crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode,
};
use ratatui::layout::{Alignment, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, BorderType, Borders, Clear, Paragraph, Wrap};
use ratatui::{Frame, Terminal};
use ratatui_image::picker::Picker;
use ratatui_image::protocol::StatefulProtocol;
use ratatui_image::{FontSize, Resize, StatefulImage};
use std::collections::{HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, TryRecvError};
use std::time::{Duration, Instant};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

const TOP_HEIGHT: u16 = 1;
const GAP_X: u16 = 0;
const GAP_Y: u16 = 0;
const SIDE_MARGIN: u16 = 2;
const DEFAULT_GRID_ROWS: usize = 3;
const VIDEO_DEFAULT_FILTER: &str = "!xxx !music";
const MUSIC_DEFAULT_FOLDER: &str = "music";
const FILTER_MENU_ENTRIES: usize = 4;
const PLAYING_COLOR: Color = Color::Green;
const PLAYLIST_COLOR: Color = Color::Cyan;
const ICON_PLAY: &str = "\u{f04b}";
const ICON_PAUSE: &str = "\u{f04c}";
const ICON_VOLUME: &str = "\u{f028}";
const ICON_SHUFFLE: &str = "\u{f074}";
const ICON_TASKS: &str = "\u{f021}";
const ICON_MUSIC: &str = "\u{f001}";
const ELLIPSIS: &str = "…";
const DELETE_MENU_ENTRIES: [&str; 4] = [
    "Everything (record+thumb+file)",
    "Metadata + thumbnail",
    "Local video only",
    "Cancel",
];

struct CachedThumb {
    checksum: Option<String>,
    proto: StatefulProtocol,
    aspect: f64,
    grid: Option<GridThumb>,
    cover: Option<GridThumb>,
}

struct GridThumb {
    target: (u32, u32),
    proto: StatefulProtocol,
}

struct MusicPanelMetrics {
    sidebar: Rect,
    cover_cols: u16,
    cover_rows: u16,
    cover_side_px: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct FolderFilter {
    folder: String,
    terms: Vec<String>,
}

impl FolderFilter {
    fn parse(raw: &str) -> Self {
        let trimmed = raw.trim();
        let (folder_part, rest) = match trimmed.find('!') {
            Some(index) => (&trimmed[..index], &trimmed[index..]),
            None => (trimmed, ""),
        };
        let folder = folder_part.trim().trim_matches('/').trim().to_string();
        let mut terms = Vec::new();
        for token in rest.split_whitespace() {
            if let Some(term) = token.strip_prefix('!') {
                let term = term.trim();
                if !term.is_empty() {
                    terms.push(term.to_string());
                }
            }
        }
        Self { folder, terms }
    }

    fn is_empty(&self) -> bool {
        self.folder.is_empty() && self.terms.is_empty()
    }

    fn to_filter_string(&self) -> String {
        let mut parts = Vec::new();
        if !self.folder.is_empty() {
            parts.push(self.folder.clone());
        }
        for term in &self.terms {
            parts.push(format!("!{term}"));
        }
        parts.join(" ")
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct VideoFilters {
    oldest_first: bool,
    only_url: bool,
    only_local: bool,
    missing_local: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EditField {
    Title,
    Url,
}

struct FolderFinderEntry {
    label: String,
    folder: String,
    matched: Vec<usize>,
    prefix: bool,
    start: usize,
    span: usize,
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
    edit_key: Option<String>,
}

impl UrlImportPicker {
    fn new(urls: Vec<String>) -> Self {
        Self {
            urls,
            marked: HashSet::new(),
            query: String::new(),
            index: 0,
            edit_key: None,
        }
    }

    fn new_for_edit(urls: Vec<String>, key: String) -> Self {
        Self {
            urls,
            marked: HashSet::new(),
            query: String::new(),
            index: 0,
            edit_key: Some(key),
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

struct PlayEntry {
    key: String,
    path: String,
    cover: Option<PathBuf>,
}

struct DownloadPopup {
    targets: Vec<DownloadTarget>,
    quality_index: usize,
}

#[derive(Clone, Default)]
struct ModeStateSnapshot {
    query: String,
    marked: HashSet<String>,
    current_key: Option<String>,
    top_row: usize,
    filters: VideoFilters,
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
    succeeded_keys: Vec<String>,
    music_mode: bool,
}

enum RecordMove {
    Moved,
    Assigned,
    Unchanged,
}

struct GridMetrics {
    grid: Rect,
    offset_x: u16,
    offset_y: u16,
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

    let picker =
        normalize_picker_font(Picker::from_query_stdio().unwrap_or_else(|_| Picker::halfblocks()));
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
    let initial_size = terminal.size()?;
    let initial_area = Rect::new(0, 0, initial_size.width, initial_size.height);
    app.grid_rows = app.default_grid_rows(initial_area);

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
                Event::Resize(width, height) => {
                    let area = Rect::new(0, 0, width, height);
                    app.grid_rows = app.grid_rows.min(app.max_grid_rows(area)).max(1);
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
    search_cursor: usize,
    folder_index: usize,
    folders: Vec<String>,
    query: String,
    total_visible: usize,
    grid_rows: usize,
    thumbs: HashMap<String, CachedThumb>,
    failed_thumbs: HashSet<String>,
    players: Vec<Player>,
    music: Option<MusicSession>,
    music_mode: bool,
    music_random: bool,
    music_queue_scroll: Option<usize>,
    scan_rx: Option<Receiver<std::result::Result<import::ScanSummary, String>>>,
    clipboard_rx: Option<Receiver<std::result::Result<Vec<String>, String>>>,
    import_rx: Option<Receiver<std::result::Result<ImportSummary, String>>>,
    download_rx: Option<Receiver<std::result::Result<DownloadSummary, String>>>,
    online_menu_open: bool,
    online_menu_index: usize,
    edit_menu_open: bool,
    edit_menu_index: usize,
    edit_url_menu_open: bool,
    edit_url_menu_index: usize,
    edit_field: Option<EditField>,
    edit_input: String,
    edit_cursor: usize,
    edit_target_key: Option<String>,
    clipboard_edit_key: Option<String>,
    create_open: bool,
    create_step: usize,
    create_title: String,
    create_url: String,
    create_input: String,
    create_cursor: usize,
    online_url_picker: Option<UrlImportPicker>,
    url_list_open: bool,
    url_list_input: String,
    download_popup: Option<DownloadPopup>,
    move_folder_open: bool,
    move_folder_input: String,
    move_folder_index: usize,
    move_folder_targets: Vec<String>,
    delete_menu_open: bool,
    delete_menu_index: usize,
    delete_menu_targets: Vec<String>,
    filters: VideoFilters,
    filter_menu_open: bool,
    filter_menu_index: usize,
    saved_video_state: Option<ModeStateSnapshot>,
    saved_music_state: Option<ModeStateSnapshot>,
    status: String,
    needs_clear: bool,
    should_quit: bool,
}

impl App {
    fn new(config: Config, lib: Library, picker: Picker) -> Result<Self> {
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
            search_cursor: 0,
            folder_index: 0,
            folders: Vec::new(),
            query: VIDEO_DEFAULT_FILTER.to_string(),
            total_visible: 0,
            grid_rows: DEFAULT_GRID_ROWS,
            thumbs: HashMap::new(),
            failed_thumbs: HashSet::new(),
            players: Vec::new(),
            music: None,
            music_mode: false,
            music_random: false,
            music_queue_scroll: None,
            scan_rx: None,
            clipboard_rx: None,
            import_rx: None,
            download_rx: None,
            online_menu_open: false,
            online_menu_index: 0,
            edit_menu_open: false,
            edit_menu_index: 0,
            edit_url_menu_open: false,
            edit_url_menu_index: 0,
            edit_field: None,
            edit_input: String::new(),
            edit_cursor: 0,
            edit_target_key: None,
            clipboard_edit_key: None,
            create_open: false,
            create_step: 0,
            create_title: String::new(),
            create_url: String::new(),
            create_input: String::new(),
            create_cursor: 0,
            online_url_picker: None,
            url_list_open: false,
            url_list_input: String::new(),
            download_popup: None,
            move_folder_open: false,
            move_folder_input: String::new(),
            move_folder_index: 0,
            move_folder_targets: Vec::new(),
            delete_menu_open: false,
            delete_menu_index: 0,
            delete_menu_targets: Vec::new(),
            filters: VideoFilters::default(),
            filter_menu_open: false,
            filter_menu_index: 0,
            saved_video_state: None,
            saved_music_state: Some(ModeStateSnapshot {
                query: MUSIC_DEFAULT_FOLDER.to_string(),
                ..Default::default()
            }),
            status: String::new(),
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
        let folder_filter = FolderFilter::parse(&self.query);
        if !folder_filter.is_empty() {
            items.retain(|video| video_matches_filter(video, &folder_filter, &videos_root));
        }
        let filters = self.filters;
        items.retain(|video| video_matches_filters(video, filters));
        if filters.oldest_first {
            items.sort_by(|left, right| {
                left.updated_at
                    .cmp(&right.updated_at)
                    .then_with(|| left.key.cmp(&right.key))
            });
        } else {
            items.sort_by(|left, right| {
                right
                    .updated_at
                    .cmp(&left.updated_at)
                    .then_with(|| left.key.cmp(&right.key))
            });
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
        self.status = format!("Scanning {}…", config.videos_root.display());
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
                        let before = self.grid_signature();
                        if let Err(error) = self.refresh() {
                            self.status = format!("Refresh failed: {error:#}");
                        } else if self.grid_signature() != before {
                            self.needs_clear = true;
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
                let edit_key = self.clipboard_edit_key.take();
                match result {
                    Ok(urls) if urls.is_empty() => {
                        self.show_notice("No HTTP/HTTPS URLs in clipboard history".to_string());
                    }
                    Ok(urls) => {
                        let count = urls.len();
                        self.online_url_picker = Some(match edit_key {
                            Some(key) => UrlImportPicker::new_for_edit(urls, key),
                            None => UrlImportPicker::new(urls),
                        });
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
                self.clipboard_edit_key = None;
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
                        let before = self.grid_signature();
                        if let Err(error) = self.refresh() {
                            self.status = format!("Refresh failed: {error:#}");
                        } else if self.grid_signature() != before {
                            self.needs_clear = true;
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
                        if !summary.succeeded_keys.is_empty() {
                            self.remove_marked_keys_for_mode(
                                summary.music_mode,
                                &summary.succeeded_keys,
                            );
                        }
                        self.failed_thumbs.clear();
                        let before = self.grid_signature();
                        if let Err(error) = self.refresh() {
                            self.status = format!("Refresh failed: {error:#}");
                        } else if self.grid_signature() != before {
                            self.needs_clear = true;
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
        self.status = text;
    }

    fn edit_menu_entries(&self) -> Vec<String> {
        vec!["Title".to_string(), "URL".to_string()]
    }

    fn edit_url_menu_entries(&self) -> Vec<String> {
        vec!["Manual".to_string(), "Clipboard".to_string()]
    }

    fn open_edit_menu(&mut self) {
        if self.items.get(self.current).is_none() {
            self.status = "No video selected".to_string();
            return;
        }
        self.edit_menu_open = true;
        self.edit_menu_index = 0;
        self.status = "Edit: choose title or URL".to_string();
    }

    fn close_edit_input(&mut self) {
        self.edit_field = None;
        self.edit_input.clear();
        self.edit_cursor = 0;
        self.edit_target_key = None;
    }

    fn cancel_edit(&mut self) {
        self.edit_menu_open = false;
        self.edit_menu_index = 0;
        self.edit_url_menu_open = false;
        self.edit_url_menu_index = 0;
        self.close_edit_input();
        self.status = "Edit cancelled".to_string();
    }

    fn cancel_edit_url_menu(&mut self) {
        self.edit_url_menu_open = false;
        self.edit_url_menu_index = 0;
        self.edit_target_key = None;
        self.status = "Edit cancelled".to_string();
    }

    fn choose_edit_menu(&mut self, option: usize) {
        let Some(key) = self.items.get(self.current).map(|video| video.key.clone()) else {
            self.edit_menu_open = false;
            self.status = "No video selected".to_string();
            return;
        };
        self.edit_menu_open = false;
        self.edit_menu_index = 0;
        self.edit_input.clear();
        self.edit_cursor = 0;
        self.edit_target_key = Some(key);
        if option == 0 {
            self.edit_field = Some(EditField::Title);
            self.status = "Edit title: Enter save, Esc cancel".to_string();
        } else {
            self.edit_url_menu_open = true;
            self.edit_url_menu_index = 0;
            self.status = "Edit URL: choose manual or clipboard".to_string();
        }
    }

    fn choose_edit_url_menu(&mut self, option: usize) {
        self.edit_url_menu_open = false;
        self.edit_url_menu_index = 0;
        let Some(key) = self.edit_target_key.clone() else {
            self.status = "No video selected".to_string();
            return;
        };
        if option == 0 {
            self.edit_field = Some(EditField::Url);
            self.edit_input.clear();
            self.edit_cursor = 0;
            self.status = "Edit URL: Enter save, Esc cancel".to_string();
        } else {
            self.edit_target_key = None;
            self.start_clipboard_read(Some(key));
        }
    }

    fn commit_edit_title(&mut self) {
        let title = self.edit_input.trim().to_string();
        if title.is_empty() {
            self.status = "Title cannot be empty".to_string();
            return;
        }
        let Some(key) = self.edit_target_key.clone() else {
            return;
        };
        let Some(mut video) = self.items.iter().find(|video| video.key == key).cloned() else {
            self.status = "Selected video no longer exists".to_string();
            return;
        };
        if video.title.as_deref() == Some(title.as_str()) {
            self.close_edit_input();
            self.status = "Title unchanged".to_string();
            return;
        }
        video.title = Some(title.clone());
        video.updated_at = now_unix();
        match self.lib.update_video(&video) {
            Ok(()) => {
                self.close_edit_input();
                if let Err(error) = self.refresh() {
                    self.status = format!("Refresh failed: {error:#}");
                } else {
                    self.status = format!("Title updated: {title}");
                }
            }
            Err(error) => {
                self.status = format!("Title update failed: {error:#}");
            }
        }
    }

    fn save_video_url(&mut self, key: &str, url: Option<String>) -> Result<bool> {
        let Some(mut video) = self.items.iter().find(|video| video.key == key).cloned() else {
            bail!("Selected video no longer exists");
        };
        if video.url == url {
            return Ok(false);
        }
        video.url = url;
        video.updated_at = now_unix();
        self.lib.update_video(&video)?;
        self.refresh()?;
        Ok(true)
    }

    fn commit_edit_url(&mut self) {
        let Some(key) = self.edit_target_key.clone() else {
            return;
        };
        let raw = self.edit_input.trim();
        let url = if raw.is_empty() {
            None
        } else {
            match online::normalize_url(raw) {
                Some(url) => Some(url),
                None => {
                    self.status = "Enter a valid HTTP/HTTPS URL".to_string();
                    return;
                }
            }
        };
        match self.save_video_url(&key, url.clone()) {
            Ok(changed) => {
                self.close_edit_input();
                if !changed {
                    self.status = "URL unchanged".to_string();
                } else if let Some(url) = url {
                    self.status = format!("URL updated: {url}");
                } else {
                    self.status = "URL cleared".to_string();
                }
            }
            Err(error) => {
                self.status = format!("URL update failed: {error:#}");
            }
        }
    }

    fn commit_clipboard_url(&mut self, key: &str, raw: &str) {
        let Some(url) = online::normalize_url(raw) else {
            self.status = "Clipboard URL is not a valid HTTP/HTTPS URL".to_string();
            return;
        };
        match self.save_video_url(key, Some(url.clone())) {
            Ok(changed) => {
                self.close_edit_input();
                if changed {
                    self.status = format!("URL updated: {url}");
                } else {
                    self.status = "URL unchanged".to_string();
                }
            }
            Err(error) => {
                self.status = format!("URL update failed: {error:#}");
            }
        }
    }

    fn cancel_edit_input(&mut self) {
        self.close_edit_input();
        self.status = "Edit cancelled".to_string();
    }

    fn create_prompt(&self) -> &'static str {
        match self.create_step {
            0 => "New 1/3 Title> ",
            1 => "New 2/3 URL> ",
            _ => "New 3/3 Thumbnail path> ",
        }
    }

    fn open_create_video(&mut self) {
        self.create_open = true;
        self.create_step = 0;
        self.create_title.clear();
        self.create_url.clear();
        self.create_input.clear();
        self.create_cursor = 0;
        self.status = "Create video: title, URL, and/or thumbnail path".to_string();
    }

    fn close_create_video(&mut self) {
        self.create_open = false;
        self.create_step = 0;
        self.create_title.clear();
        self.create_url.clear();
        self.create_input.clear();
        self.create_cursor = 0;
    }

    fn cancel_create_video(&mut self) {
        self.close_create_video();
        self.status = "Create cancelled".to_string();
    }

    fn submit_create_step(&mut self) {
        match self.create_step {
            0 => {
                self.create_title = self.create_input.trim().to_string();
                self.create_input.clear();
                self.create_cursor = 0;
                self.create_step = 1;
                self.status = "Create video: URL (optional)".to_string();
            }
            1 => {
                let raw = self.create_input.trim();
                if raw.is_empty() {
                    self.create_url.clear();
                } else {
                    match online::normalize_url(raw) {
                        Some(url) => self.create_url = url,
                        None => {
                            self.status = "Enter a valid HTTP/HTTPS URL or leave empty".to_string();
                            return;
                        }
                    }
                }
                self.create_input.clear();
                self.create_cursor = 0;
                self.create_step = 2;
                self.status = "Create video: thumbnail path (optional)".to_string();
            }
            _ => self.commit_create_video(),
        }
    }

    fn commit_create_video(&mut self) {
        let title = self.create_title.trim().to_string();
        let url = self.create_url.trim().to_string();
        let thumb_raw = self.create_input.trim().to_string();
        if title.is_empty() && url.is_empty() && thumb_raw.is_empty() {
            self.status = "Enter at least a title, URL, or thumbnail path".to_string();
            return;
        }
        let key = manual_video_key();
        let mut thumb_path = None;
        let mut thumb_checksum = None;
        if !thumb_raw.is_empty() {
            let expanded = expand_tilde(&thumb_raw);
            let path = PathBuf::from(&expanded);
            if !path.is_file() {
                self.status = format!("Thumbnail not found: {expanded}");
                return;
            }
            match media::normalize_thumbnail_image(
                &path,
                &self.config.thumbs_dir(),
                &key,
                self.config.thumb_width,
                media::ThumbFormat::Jpeg,
            ) {
                Ok(thumb) => {
                    thumb_path = Some(thumb.filename);
                    thumb_checksum = Some(thumb.checksum);
                }
                Err(error) => {
                    self.status =
                        format!("Thumbnail failed: {}", first_line(&format!("{error:#}")));
                    return;
                }
            }
        }
        let title = if !title.is_empty() {
            title
        } else if !url.is_empty() {
            url.clone()
        } else {
            Path::new(&thumb_raw)
                .file_name()
                .and_then(|name| name.to_str())
                .unwrap_or(&thumb_raw)
                .to_string()
        };
        let video = Video {
            key: key.clone(),
            url: if url.is_empty() { None } else { Some(url) },
            fingerprint: None,
            title: Some(title.clone()),
            ext: None,
            format_id: None,
            thumb_path,
            thumb_checksum,
            source: "manual".to_string(),
            frame_timestamp: None,
            duration: None,
            width: None,
            height: None,
            codec: None,
            size: None,
            updated_at: now_unix(),
            folder: None,
            locations: Vec::new(),
        };
        match self.lib.insert_video_without_path(&video) {
            Ok(()) => {
                self.close_create_video();
                let before = self.grid_signature();
                match self.refresh() {
                    Ok(()) => {
                        if self.grid_signature() != before {
                            self.needs_clear = true;
                        }
                        self.status = format!("Created: {title}");
                    }
                    Err(error) => {
                        self.status = format!("Refresh failed: {error:#}");
                    }
                }
            }
            Err(error) => {
                if let Some(name) = video.thumb_path.as_deref() {
                    let _ = std::fs::remove_file(self.config.thumb_file(name));
                }
                self.status = format!("Create failed: {}", first_line(&format!("{error:#}")));
            }
        }
    }

    fn open_online_menu(&mut self) {
        self.online_menu_open = true;
        self.online_menu_index = 0;
        self.status = "URL import: choose a source".to_string();
    }

    fn start_clipboard_read(&mut self, edit_key: Option<String>) {
        if self.clipboard_rx.is_some() {
            self.status = "Clipboard read already running".to_string();
            return;
        }
        self.clipboard_edit_key = edit_key;
        let (sender, receiver) = mpsc::channel();
        self.clipboard_rx = Some(receiver);
        self.status = "Reading clipboard history…".to_string();
        std::thread::spawn(move || {
            let result = online::read_clipboard_urls().map_err(|error| format!("{error:#}"));
            let _ = sender.send(result);
        });
    }

    fn choose_online_menu(&mut self, option: usize) {
        self.online_menu_open = false;
        if option == 0 {
            self.start_clipboard_read(None);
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
            let parsed = FolderFilter::parse(&self.query);
            (!parsed.folder.is_empty()).then_some(parsed.folder)
        };
        let (sender, receiver) = mpsc::channel();
        self.import_rx = Some(receiver);
        self.status = format!("Importing {count} online URL(s)…");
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
                        folder: video.folder.clone(),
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
        let quality_index = online::DOWNLOAD_QUALITY_PRESETS
            .iter()
            .position(|height| *height == Some(online::DOWNLOAD_DEFAULT_HEIGHT))
            .unwrap_or(0);
        self.download_popup = Some(DownloadPopup {
            targets,
            quality_index,
        });
        self.status = "Download: choose quality".to_string();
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
        let config = self.config.clone();
        let music_mode = self.music_mode;
        let destinations: Vec<PathBuf> = popup
            .targets
            .iter()
            .map(|target| download_destination(&config, target.folder.as_deref()))
            .collect();
        let destination_text = summarize_destinations(&destinations);
        let target_count = popup.targets.len();
        let (sender, receiver) = mpsc::channel();
        self.download_rx = Some(receiver);
        self.status = format!(
            "Downloading {target_count} video(s) at {} to {destination_text}…",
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
                    succeeded_keys: Vec::new(),
                    music_mode,
                };
                for target in popup.targets {
                    let key = target.key.clone();
                    let destination = download_destination(&config, target.folder.as_deref());
                    if !summary.destinations.contains(&destination) {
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
                                if imported.video.folder.as_deref() != target.folder.as_deref() {
                                    library.set_video_folder(
                                        &target.key,
                                        target.folder.as_deref(),
                                        now_unix(),
                                    )?;
                                }
                                Ok(imported)
                            });
                    match outcome {
                        Ok(_) => {
                            summary.succeeded += 1;
                            summary.succeeded_keys.push(key);
                        }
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
    }

    fn commit_move_folder(&mut self) {
        let raw = self.move_folder_input.trim().to_string();
        if let Err(error) = parse_folder_path(&raw) {
            self.status = format!("Invalid folder: {error}");
            return;
        }
        let entries = self.move_folder_entries();
        if entries.is_empty() {
            self.status = "No matching destination folder".to_string();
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
        let mut succeeded_keys = Vec::new();
        let mut failed: Vec<(String, String)> = Vec::new();
        for key in keys {
            match self.move_video_to_folder(key, target.as_deref()) {
                Ok(RecordMove::Moved) => {
                    moved += 1;
                    succeeded_keys.push(key.clone());
                }
                Ok(RecordMove::Assigned) => {
                    assigned += 1;
                    succeeded_keys.push(key.clone());
                }
                Ok(RecordMove::Unchanged) => {
                    unchanged += 1;
                    succeeded_keys.push(key.clone());
                }
                Err(error) => failed.push((key.clone(), format!("{error:#}"))),
            }
        }
        for key in &succeeded_keys {
            self.marked.remove(key);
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

    fn content_area(&self, area: Rect) -> Rect {
        let top = TOP_HEIGHT.min(area.height);
        Rect::new(
            area.x,
            area.y + top,
            area.width,
            area.height.saturating_sub(top),
        )
    }

    fn has_running_task(&self) -> bool {
        self.scan_rx.is_some()
            || self.clipboard_rx.is_some()
            || self.import_rx.is_some()
            || self.download_rx.is_some()
    }

    fn clear_status(&mut self) {
        self.status.clear();
    }

    fn grid_signature(&self) -> Vec<(String, Option<String>, Option<String>, Option<String>)> {
        self.items
            .iter()
            .map(|video| {
                (
                    video.key.clone(),
                    video.title.clone(),
                    video.thumb_path.clone(),
                    video.thumb_checksum.clone(),
                )
            })
            .collect()
    }

    fn music_sidebar_width(&self, area: Rect) -> u16 {
        let width = self.content_area(area).width;
        if width < 50 {
            return (width / 2).max(1);
        }
        (width * 2 / 5).clamp(36, 48).min(width.saturating_sub(24))
    }

    fn gallery_area(&self, area: Rect) -> Rect {
        let content = self.content_area(area);
        if !self.music_mode {
            return content;
        }
        let width = self.music_sidebar_width(area);
        Rect::new(
            content.x,
            content.y,
            content.width.saturating_sub(width),
            content.height,
        )
    }

    fn music_sidebar_rect(&self, area: Rect) -> Rect {
        let content = self.content_area(area);
        let width = self.music_sidebar_width(area).min(content.width);
        Rect::new(
            content.x + content.width.saturating_sub(width),
            content.y,
            width,
            content.height,
        )
    }

    fn music_panel_metrics(&self, area: Rect) -> MusicPanelMetrics {
        let sidebar = self.music_sidebar_rect(area);
        let font = self.picker.font_size();
        let inner_width = sidebar.width.max(1);
        let now_overhead = 5u16;
        let queue_min_height = 7u16;
        let (cover_cols, cover_rows) = if sidebar.height >= now_overhead + 1 + queue_min_height {
            let max_cover_rows = sidebar.height - now_overhead - queue_min_height;
            music_cover_cells(inner_width, max_cover_rows, font.width, font.height)
        } else {
            (0, 0)
        };
        let cover_side_px = if cover_cols > 0 && cover_rows > 0 {
            (cover_cols as u32 * font.width.max(1) as u32)
                .min(cover_rows as u32 * font.height.max(1) as u32)
        } else {
            0
        };
        MusicPanelMetrics {
            sidebar,
            cover_cols,
            cover_rows,
            cover_side_px,
        }
    }

    fn metrics(&self, area: Rect) -> GridMetrics {
        self.metrics_for_rows(area, self.grid_rows.max(1))
    }

    fn metrics_for_rows(&self, area: Rect, requested_rows: usize) -> GridMetrics {
        let grid = self.gallery_area(area);
        let font = self.picker.font_size();
        let font_w = font.width.max(1) as u32;
        let font_h = font.height.max(1) as u32;
        let max_rows_by_height = ((grid.height.saturating_add(GAP_Y)) / (3 + GAP_Y)).max(1);
        let rows = requested_rows
            .max(1)
            .min(max_rows_by_height as usize)
            .max(1) as u16;
        let slot_h_limit = grid.height.saturating_add(GAP_Y) / rows;
        let box_h_limit = slot_h_limit.saturating_sub(GAP_Y).max(3);
        let inner_h_limit = box_h_limit.saturating_sub(2);
        let inner_w_limit = grid.width.saturating_sub(2).max(1);
        let max_w_px = inner_w_limit as u32 * font_w;
        let max_h_px = inner_h_limit as u32 * font_h;
        let (inner_w, inner_h) = fit_square_cells(max_w_px, max_h_px, font.width, font.height);
        let box_w = inner_w.saturating_add(2).max(3);
        let box_h = inner_h.saturating_add(2).max(3);
        let cols = if grid.width == 0 {
            1
        } else {
            (grid
                .width
                .saturating_add(GAP_X)
                .checked_div(box_w.saturating_add(GAP_X))
                .unwrap_or(0))
            .max(1) as usize
        };
        let cols_u16 = cols.min(u16::MAX as usize) as u16;
        let slot_w = box_w.saturating_add(GAP_X);
        let slot_h = box_h.saturating_add(GAP_Y);
        let used_w = cols_u16
            .saturating_mul(slot_w)
            .saturating_sub(GAP_X)
            .min(grid.width);
        let offset_x = grid.width.saturating_sub(used_w) / 2;
        let used_h = (rows as u16)
            .saturating_mul(slot_h)
            .saturating_sub(GAP_Y)
            .min(grid.height);
        let offset_y = grid.height.saturating_sub(used_h) / 2;
        GridMetrics {
            grid,
            offset_x,
            offset_y,
            cols,
            rows: rows as usize,
            box_w,
            box_h,
            slot_w,
            slot_h,
        }
    }

    fn grid_thumb_size_px(&self, metrics: &GridMetrics) -> (u32, u32) {
        let font = self.picker.font_size();
        (
            metrics.box_w.saturating_sub(2) as u32 * font.width.max(1) as u32,
            metrics.box_h.saturating_sub(2) as u32 * font.height.max(1) as u32,
        )
    }

    fn default_grid_rows(&self, area: Rect) -> usize {
        DEFAULT_GRID_ROWS.min(self.max_grid_rows(area)).max(1)
    }

    fn max_grid_rows(&self, area: Rect) -> usize {
        let grid = self.gallery_area(area);
        let max_rows = ((grid.height.saturating_add(GAP_Y)) / (3 + GAP_Y)).max(1) as usize;
        let min_px = self.config.min_thumb_size as u32;
        for rows in (1..=max_rows).rev() {
            let metrics = self.metrics_for_rows(area, rows);
            let (width, height) = self.grid_thumb_size_px(&metrics);
            if metrics.rows == rows && width >= min_px && height >= min_px {
                return rows;
            }
        }
        1
    }

    fn update_scroll(&mut self, area: Rect) {
        let metrics = self.metrics(area);
        if self.items.is_empty() {
            self.top_row = 0;
            return;
        }
        let cols = metrics.cols.max(1);
        let rows = metrics.rows.max(1);
        let page_size = cols * rows;
        let page_start = self.top_row.saturating_mul(cols);
        let page_end = page_start.saturating_add(page_size);
        let aligned = self.top_row % rows == 0;
        if !aligned || self.current < page_start || self.current >= page_end {
            let page = self.current / page_size;
            let desired_top = page.saturating_mul(rows);
            if self.top_row != desired_top {
                self.top_row = desired_top;
                self.needs_clear = true;
            }
        }
    }

    fn prepare_visible(&mut self, area: Rect) {
        let metrics = self.metrics(area);
        if self.music_mode {
            let panel = self.music_panel_metrics(area);
            if panel.sidebar.width >= 4 && panel.sidebar.height >= 3 && panel.cover_side_px > 0 {
                let key = self
                    .music
                    .as_ref()
                    .and_then(|session| session.display_key())
                    .cloned();
                if let Some(key) = key {
                    if let Ok(Some(mut video)) = self.lib.get_video(&key) {
                        if let Some(updated) = self.ensure_cached_thumbnail(&key, video.clone()) {
                            video = updated;
                        }
                        self.ensure_cover_thumbnail(
                            &key,
                            &video,
                            (panel.cover_side_px, panel.cover_side_px),
                        );
                    }
                }
            }
        }
        if self.items.is_empty() {
            return;
        }
        let grid_target =
            (metrics.box_w > 2 && metrics.box_h > 2).then(|| self.grid_thumb_size_px(&metrics));
        let start = self.top_row.saturating_mul(metrics.cols);
        let end = start
            .saturating_add(metrics.cols.saturating_mul(metrics.rows))
            .min(self.items.len());
        let mut visible_keys = HashSet::new();
        for index in start..end {
            let key = self.items[index].key.clone();
            let video = self.items[index].clone();
            if let Some(updated) = self.ensure_cached_thumbnail(&key, video) {
                self.items[index] = updated;
            }
            if let Some(target) = grid_target {
                let video = self.items[index].clone();
                self.ensure_grid_thumbnail(&key, &video, target);
                visible_keys.insert(key);
            }
        }
        if grid_target.is_some() {
            for (key, thumb) in &mut self.thumbs {
                if !visible_keys.contains(key) {
                    thumb.grid = None;
                }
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
                        grid: None,
                        cover: None,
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

    fn ensure_grid_thumbnail(&mut self, key: &str, video: &Video, target: (u32, u32)) {
        let Some(name) = video.thumb_path.as_deref() else {
            return;
        };
        let path = self.config.thumb_file(name);
        let Some(cached) = self.thumbs.get_mut(key) else {
            return;
        };
        if cached
            .grid
            .as_ref()
            .is_some_and(|grid| grid.target == target)
        {
            return;
        }
        match load_grid_thumbnail(&self.picker, &path, target.0, target.1) {
            Ok(proto) => {
                cached.grid = Some(GridThumb { target, proto });
            }
            Err(error) => {
                cached.grid = None;
                self.status = format!(
                    "Thumbnail crop failed for {}: {error}",
                    video.display_title()
                );
            }
        }
    }

    fn ensure_cover_thumbnail(&mut self, key: &str, video: &Video, target: (u32, u32)) {
        let Some(name) = video.thumb_path.as_deref() else {
            return;
        };
        let path = self.config.thumb_file(name);
        let Some(cached) = self.thumbs.get_mut(key) else {
            return;
        };
        if cached
            .cover
            .as_ref()
            .is_some_and(|cover| cover.target == target)
        {
            return;
        }
        match load_grid_thumbnail(&self.picker, &path, target.0, target.1) {
            Ok(proto) => {
                cached.cover = Some(GridThumb { target, proto });
            }
            Err(error) => {
                cached.cover = None;
                self.status = format!("Cover crop failed for {}: {error}", video.display_title());
            }
        }
    }

    fn draw(&mut self, frame: &mut Frame) {
        let area = frame.area();
        self.draw_top(frame, area);
        self.draw_gallery(frame, area);
        if self.music_mode {
            self.draw_music_sidebar(frame, area);
        }
        if self.show_info {
            self.draw_info(frame, area);
        } else if self.show_help {
            self.draw_help(frame, area);
        } else if self.online_url_picker.is_some() {
            self.draw_url_picker(frame, area);
        } else if self.url_list_open {
            self.draw_url_list(frame, area);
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
            } else if FolderFilter::parse(query).terms.is_empty() {
                format!("No videos in folder \"{query}\".\nPress / to pick another folder.")
            } else {
                format!("No videos match filter \"{query}\".\nPress / to change the filter.")
            };
            let paragraph = Paragraph::new(message)
                .wrap(Wrap { trim: true })
                .style(Style::default().fg(Color::DarkGray));
            frame.render_widget(paragraph, metrics.grid);
            return;
        }

        let playing = self.playing_keys();
        let playlist = self.playlist_keys();
        let font = self.picker.font_size();
        let start = self.top_row.saturating_mul(metrics.cols);
        let end = start
            .saturating_add(metrics.cols.saturating_mul(metrics.rows))
            .min(self.items.len());
        for index in start..end {
            let row = index / metrics.cols;
            let col = index % metrics.cols;
            let rel_row = row - self.top_row;
            let cell_x = metrics.grid.x + metrics.offset_x + (col as u16) * metrics.slot_w;
            let cell_y = metrics.grid.y + metrics.offset_y + (rel_row as u16) * metrics.slot_h;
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
            let is_playlist = playlist.contains(&key);
            let (color, border_type, bold) =
                border_visual(is_current, is_marked, is_playing, is_playlist);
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
                if let Some(grid) = cached.grid.as_mut() {
                    let image =
                        StatefulImage::<StatefulProtocol>::default().resize(Resize::Scale(None));
                    frame.render_stateful_widget(image, inner, &mut grid.proto);
                } else {
                    let content = fit_content_rect(inner, cached.aspect, font.width, font.height);
                    if content.width == 0 || content.height == 0 {
                        continue;
                    }
                    let image =
                        StatefulImage::<StatefulProtocol>::default().resize(Resize::Scale(None));
                    frame.render_stateful_widget(image, content, &mut cached.proto);
                }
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

    fn music_status_line(&self, session: &MusicSession) -> String {
        let state = session.ipc.state();
        let state_icon = music_state_icon(session);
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
            parts.push(format!("{ICON_VOLUME} {:.0}", volume));
        }
        if parts.is_empty() {
            state_icon.to_string()
        } else {
            format!("{state_icon} {}", parts.join("   "))
        }
    }

    fn music_queue_height(&self, area: Rect) -> usize {
        let panel = self.music_panel_metrics(area);
        let sidebar = panel.sidebar;
        if sidebar.width < 4 || sidebar.height < 3 {
            return 0;
        }
        let cover_rows = panel.cover_rows.min(sidebar.height.saturating_sub(1));
        let status_title_y = if cover_rows > 0 {
            sidebar.y.saturating_add(1).saturating_add(cover_rows)
        } else {
            sidebar.y
        };
        let status_y = status_title_y.saturating_add(1);
        let divider_y = status_y.saturating_add(2);
        let queue_y = divider_y.saturating_add(1);
        if queue_y >= sidebar.bottom() {
            0
        } else {
            sidebar.bottom().saturating_sub(queue_y) as usize
        }
    }

    fn music_queue_window(&self, area: Rect) -> Option<(usize, usize, usize)> {
        let session = self.music.as_ref()?;
        let queue_len = session.queue.len();
        if queue_len == 0 {
            return None;
        }
        let height = self.music_queue_height(area);
        if height == 0 {
            return None;
        }
        let current_index = music_current_index(session);
        let start = music_queue_start(queue_len, current_index, height, self.music_queue_scroll);
        Some((start, queue_len, height))
    }

    fn music_scroll_queue(&mut self, area: Rect, delta: isize) {
        let Some((start, queue_len, height)) = self.music_queue_window(area) else {
            return;
        };
        let max_start = queue_len.saturating_sub(height);
        if max_start == 0 {
            return;
        }
        let next = if delta < 0 {
            start.saturating_sub(delta.unsigned_abs())
        } else {
            start.saturating_add(delta as usize).min(max_start)
        };
        self.music_queue_scroll = Some(next);
        self.clear_status();
    }

    fn music_jump_queue_digit(&mut self, area: Rect, digit: usize) {
        let Some((start, queue_len, height)) = self.music_queue_window(area) else {
            return;
        };
        let end = (start + height).min(queue_len);
        let Some(index) = music_digit_index(start, end, digit) else {
            return;
        };
        let result = self
            .music
            .as_mut()
            .map(|session| session.ipc.play_playlist_index(index));
        match result {
            Some(Ok(())) => {
                self.music_queue_scroll = Some(start);
                self.clear_status();
            }
            Some(Err(error)) => self.music_failed("jump", error),
            None => {}
        }
    }

    fn draw_music_sidebar(&mut self, frame: &mut Frame, area: Rect) {
        let panel = self.music_panel_metrics(area);
        let sidebar = panel.sidebar;
        if sidebar.width < 4 || sidebar.height < 3 {
            return;
        }
        let Some(session) = self.music.as_ref() else {
            let lines = vec![
                Line::from("No music playing."),
                Line::from("Enter: play selected"),
                Line::from("a: add to playlist"),
                Line::from("Tab: normal mode"),
            ];
            frame.render_widget(
                Paragraph::new(lines)
                    .wrap(Wrap { trim: true })
                    .style(Style::default().fg(Color::Gray)),
                sidebar,
            );
            return;
        };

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
        let current_index = music_current_index(session);
        let status_line = self.music_status_line(session);

        let cover_cols = panel.cover_cols.min(sidebar.width);
        let cover_rows = panel.cover_rows.min(sidebar.height.saturating_sub(1));
        let cover_x = sidebar.x + sidebar.width.saturating_sub(cover_cols) / 2;
        let cover_y = sidebar.y.saturating_add(1);
        if cover_cols > 0 && cover_rows > 0 {
            let cover_area = Rect::new(cover_x, cover_y, cover_cols, cover_rows);
            let cover = current_key
                .as_deref()
                .and_then(|key| self.thumbs.get_mut(key))
                .and_then(|cached| cached.cover.as_mut());
            if let Some(cover) = cover {
                let image =
                    StatefulImage::<StatefulProtocol>::default().resize(Resize::Scale(None));
                frame.render_stateful_widget(image, cover_area, &mut cover.proto);
            } else {
                frame.render_widget(
                    Paragraph::new("[no thumbnail]")
                        .alignment(Alignment::Center)
                        .style(Style::default().fg(Color::DarkGray)),
                    cover_area,
                );
            }
        }

        let status_title_y = if cover_rows > 0 {
            cover_y + cover_rows
        } else {
            sidebar.y
        };
        let status_y = status_title_y.saturating_add(1);
        let divider_y = status_y.saturating_add(2);
        let queue_y = divider_y.saturating_add(1);

        if status_title_y < sidebar.bottom() {
            let title = single_line_title(&current_title, sidebar.width as usize);
            frame.render_widget(
                Paragraph::new(Span::styled(
                    title,
                    Style::default()
                        .fg(PLAYING_COLOR)
                        .add_modifier(Modifier::BOLD),
                )),
                Rect::new(sidebar.x, status_title_y, sidebar.width, 1),
            );
        }
        if status_y < sidebar.bottom() {
            frame.render_widget(
                Paragraph::new(Span::styled(
                    shorten_for_display(&status_line, sidebar.width as usize),
                    Style::default().fg(Color::Gray),
                )),
                Rect::new(sidebar.x, status_y, sidebar.width, 1),
            );
        }
        if cover_cols > 0 && divider_y < sidebar.bottom() {
            let queue_position = if queue.is_empty() {
                "0/0".to_string()
            } else {
                format!("{}/{}", current_index + 1, queue.len())
            };
            let label = if self.music_random {
                format!("{queue_position}  {ICON_SHUFFLE}")
            } else {
                queue_position
            };
            let divider = divider_line(cover_cols as usize, &label);
            frame.render_widget(
                Paragraph::new(divider),
                Rect::new(cover_x, divider_y, cover_cols, 1),
            );
        }

        if queue_y >= sidebar.bottom() {
            return;
        }
        let queue_area = Rect::new(
            sidebar.x,
            queue_y,
            sidebar.width,
            sidebar.bottom().saturating_sub(queue_y),
        );
        if queue.is_empty() {
            frame.render_widget(
                Paragraph::new("(empty)").style(Style::default().fg(Color::DarkGray)),
                queue_area,
            );
            return;
        }
        let height = queue_area.height as usize;
        let start = music_queue_start(queue.len(), current_index, height, self.music_queue_scroll);
        let lines: Vec<Line<'static>> = queue
            .iter()
            .enumerate()
            .skip(start)
            .take(height)
            .map(|(index, (title, _))| {
                let is_current = index == current_index;
                let prefix = format!("{}. ", index + 1);
                let width = queue_area.width as usize;
                let prefix_len = prefix.chars().count();
                let label = if prefix_len >= width {
                    shorten_for_display(&prefix, width)
                } else {
                    let title = single_line_title(title, width - prefix_len);
                    format!("{prefix}{title}")
                };
                let style = if is_current {
                    Style::default()
                        .fg(PLAYING_COLOR)
                        .add_modifier(Modifier::BOLD)
                } else {
                    Style::default().fg(PLAYLIST_COLOR)
                };
                Line::from(Span::styled(label, style))
            })
            .collect();
        frame.render_widget(Paragraph::new(lines), queue_area);
    }

    fn draw_top(&self, frame: &mut Frame, area: Rect) {
        if TOP_HEIGHT.min(area.height) == 0 || area.width == 0 {
            return;
        }
        if self.search_open {
            self.draw_search(frame, area);
            return;
        }
        if self.create_open {
            self.draw_create_video(frame, area);
            return;
        }
        if self.edit_menu_open {
            self.draw_edit_menu(frame, area);
            return;
        }
        if self.edit_url_menu_open {
            self.draw_edit_url_menu(frame, area);
            return;
        }
        if self.edit_field.is_some() {
            self.draw_edit_input(frame, area);
            return;
        }
        if self.move_folder_open {
            self.draw_move_folder(frame, area);
            return;
        }
        if self.delete_menu_open {
            self.draw_delete_menu(frame, area);
            return;
        }
        if self.download_popup.is_some() {
            self.draw_download_popup(frame, area);
            return;
        }
        if self.filter_menu_open {
            self.draw_filter_menu(frame, area);
            return;
        }
        if self.online_menu_open {
            self.draw_online_menu(frame, area);
            return;
        }
        let margin = SIDE_MARGIN.min(area.width / 2);
        let text_width = area.width.saturating_sub(margin * 2);
        if text_width == 0 {
            return;
        }
        let text_x = area.x + margin;
        let title = if self.overlay_names {
            match self.items.get(self.current) {
                Some(video) => video.display_title(),
                None => "No videos".to_string(),
            }
        } else {
            String::new()
        };
        let status_message = self.status.trim();
        let showing_status = !status_message.is_empty();
        let left_text = if showing_status {
            status_message.to_string()
        } else {
            title
        };
        let left_color = if showing_status {
            status_color(status_message)
        } else {
            Color::Cyan
        };
        let position = if self.items.is_empty() {
            "0/0".to_string()
        } else {
            format!("{}/{}", self.current + 1, self.items.len())
        };
        let metrics = self.metrics(area);
        let page_size = metrics.cols.max(1) * metrics.rows.max(1);
        let (page, page_count) = if self.items.is_empty() {
            (0, 0)
        } else {
            (
                self.top_row / metrics.rows.max(1) + 1,
                self.items.len().div_ceil(page_size),
            )
        };
        let folder_label = {
            let query = self.query.trim();
            if query.is_empty() {
                "all".to_string()
            } else {
                query.to_string()
            }
        };
        let mut tokens: Vec<(String, Color)> =
            vec![(folder_label, Color::Green), (position, Color::DarkGray)];
        if page_count > 1 {
            tokens.push((format!("p {page}/{page_count}"), Color::DarkGray));
        }
        if !self.marked.is_empty() {
            tokens.push((format!("✓ {}", self.marked.len()), Color::Magenta));
        }
        if !self.music_mode
            && self
                .music
                .as_ref()
                .is_some_and(|session| session.ipc.is_playing())
        {
            tokens.push((ICON_MUSIC.to_string(), Color::Gray));
        }
        if self.has_running_task() {
            tokens.push((ICON_TASKS.to_string(), Color::Gray));
        }
        let sep = "   ";
        let sep_len = sep.chars().count();
        let left_gap: u16 = if left_text.is_empty() { 0 } else { 2 };
        let min_left = if left_text.is_empty() {
            0
        } else {
            (text_width / 3).min(20).saturating_add(left_gap)
        };
        let max_right = text_width.saturating_sub(min_left) as usize;
        loop {
            let rest_width: usize = tokens[1..]
                .iter()
                .map(|(text, _)| text.chars().count())
                .sum();
            let separators = sep_len * tokens.len().saturating_sub(1);
            if tokens.len() <= 1 || rest_width + separators < max_right {
                break;
            }
            tokens.pop();
        }
        let separators = sep_len * tokens.len().saturating_sub(1);
        let rest_width: usize = tokens[1..]
            .iter()
            .map(|(text, _)| text.chars().count())
            .sum();
        let folder_budget = max_right.saturating_sub(rest_width + separators);
        if let Some((folder, _)) = tokens.first_mut() {
            *folder = shorten_for_display(folder, folder_budget);
        }
        let right_width_usize = tokens
            .iter()
            .map(|(text, _)| text.chars().count())
            .sum::<usize>()
            + separators;
        let right_width = right_width_usize.min(text_width as usize) as u16;
        let left_width = text_width
            .saturating_sub(right_width)
            .saturating_sub(left_gap);
        if left_width > 0 && !left_text.is_empty() {
            let left_area = Rect::new(text_x, area.y, left_width, 1);
            frame.render_widget(
                Paragraph::new(Span::styled(
                    shorten_for_display(&left_text, left_width as usize),
                    Style::default().fg(left_color),
                )),
                left_area,
            );
        }
        if right_width > 0 {
            let gap = if left_width > 0 && !left_text.is_empty() {
                left_gap
            } else {
                0
            };
            let right_area = Rect::new(text_x + left_width + gap, area.y, right_width, 1);
            let mut spans = Vec::new();
            for (index, (text, color)) in tokens.into_iter().enumerate() {
                if index > 0 {
                    spans.push(Span::styled(sep, Style::default().fg(Color::DarkGray)));
                }
                if !text.is_empty() {
                    spans.push(Span::styled(text, Style::default().fg(color)));
                }
            }
            frame.render_widget(
                Paragraph::new(Line::from(spans)).alignment(Alignment::Right),
                right_area,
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
            Line::from("Movement      h/j/k/l or arrows; Shift+h/l previous/next page"),
            Line::from("Mark          Space toggle, Shift+Space/A select all"),
            Line::from("Play          Enter selected/marked, Shift+Enter separate mpv"),
            Line::from("Music mode    Tab toggle; Enter play selection, a add to playlist"),
            Line::from(
                "Music keys    p pause, Shift+p close mpv, 0/9 or -/+ volume, ,/. seek 5s, r random",
            ),
            Line::from(
                "Music queue   Shift+arrows move, Alt+j/k scroll, Alt+0-9 jump to visible track by last digit",
            ),
            Line::from("Folders       / fuzzy find, !term exclude, !* direct only; Shift+m move"),
            Line::from("URL import    Shift+i clipboard history URLs or URL list"),
            Line::from("Edit          e edit title/URL; Shift+e create manual video"),
            Line::from(
                "Download      Shift+u selected/current (quality or audio-only) to folder or Videos root",
            ),
            Line::from("Browser       Alt+Enter open URL in Firefox"),
            Line::from("Clipboard     y copy URL, Shift+y copy local path"),
            Line::from("Details       i video information"),
            Line::from("Rows          Alt++ / Alt+- more / fewer thumbnail rows"),
            Line::from("Filters       Alt+f sort oldest/newest, only URL/local, missing local"),
            Line::from("Scan          s rescan videos folder"),
            Line::from("Overlay       Alt+t cycle title overlay"),
            Line::from("Hide/delete   d hide for this session, Shift+d delete menu"),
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

    fn draw_edit_menu(&self, frame: &mut Frame, area: Rect) {
        let options = self.edit_menu_entries();
        self.draw_choice_bar(
            frame,
            area,
            "Edit>",
            Color::Yellow,
            &options,
            self.edit_menu_index.min(options.len().saturating_sub(1)),
        );
    }

    fn draw_edit_url_menu(&self, frame: &mut Frame, area: Rect) {
        let options = self.edit_url_menu_entries();
        self.draw_choice_bar(
            frame,
            area,
            "URL>",
            Color::Yellow,
            &options,
            self.edit_url_menu_index
                .min(options.len().saturating_sub(1)),
        );
    }

    fn draw_edit_input(&self, frame: &mut Frame, area: Rect) {
        let prompt = match self.edit_field {
            Some(EditField::Title) => "Title> ",
            Some(EditField::Url) => "URL> ",
            None => return,
        };
        let margin = SIDE_MARGIN.min(area.width / 2);
        let text_width = area.width.saturating_sub(margin * 2);
        if text_width == 0 {
            return;
        }
        let text_x = area.x + margin;
        let y = area.y;
        let prompt_width = prompt.chars().count() as u16;
        let input_width = text_width.saturating_sub(prompt_width + 1) as usize;
        let (before, after) = input_window(&self.edit_input, self.edit_cursor, input_width);
        frame.render_widget(
            Paragraph::new(Line::from(vec![
                Span::styled(prompt, Style::default().fg(Color::Yellow)),
                Span::raw(before),
                Span::styled("_", Style::default().fg(Color::Yellow)),
                Span::raw(after),
            ])),
            Rect::new(text_x, y, text_width, 1),
        );
    }

    fn draw_create_video(&self, frame: &mut Frame, area: Rect) {
        let margin = SIDE_MARGIN.min(area.width / 2);
        let text_width = area.width.saturating_sub(margin * 2);
        if text_width == 0 {
            return;
        }
        let text_x = area.x + margin;
        let y = area.y;
        let prompt = self.create_prompt();
        let prompt_width = prompt.chars().count() as u16;
        let input_width = text_width.saturating_sub(prompt_width + 1) as usize;
        let (before, after) = input_window(&self.create_input, self.create_cursor, input_width);
        frame.render_widget(
            Paragraph::new(Line::from(vec![
                Span::styled(prompt, Style::default().fg(Color::Yellow)),
                Span::raw(before),
                Span::styled("_", Style::default().fg(Color::Yellow)),
                Span::raw(after),
            ])),
            Rect::new(text_x, y, text_width, 1),
        );
    }

    fn draw_search(&self, frame: &mut Frame, area: Rect) {
        let margin = SIDE_MARGIN.min(area.width / 2);
        let text_width = area.width.saturating_sub(margin * 2);
        if text_width == 0 {
            return;
        }
        let text_x = area.x + margin;
        let y = area.y;
        let prompt = "Folder> ";
        let prompt_width = prompt.chars().count() as u16;
        let cursor_width = 1u16;
        let gap_width = 3u16;
        let input_chars: Vec<char> = self.search_input.chars().collect();
        let max_input = text_width.saturating_sub(prompt_width + cursor_width + gap_width) as usize;
        let cursor = self.search_cursor.min(input_chars.len());
        let input_start = if cursor < max_input {
            0
        } else {
            cursor.saturating_sub(max_input)
        };
        let input_end = (input_start + max_input).min(input_chars.len());
        let mut shown_chars = input_chars[input_start..input_end].to_vec();
        let cursor_offset = cursor.saturating_sub(input_start).min(shown_chars.len());
        shown_chars.insert(cursor_offset, '_');
        let before_cursor: String = shown_chars[..cursor_offset].iter().collect();
        let after_cursor: String = shown_chars[cursor_offset + 1..].iter().collect();
        let input_width = shown_chars.len() as u16;
        let prompt_total = prompt_width + input_width;
        let prompt_area = Rect::new(text_x, y, prompt_total.min(text_width), 1);
        frame.render_widget(
            Paragraph::new(Line::from(vec![
                Span::styled(prompt, Style::default().fg(Color::Yellow)),
                Span::raw(before_cursor),
                Span::styled("_", Style::default().fg(Color::Yellow)),
                Span::raw(after_cursor),
            ])),
            prompt_area,
        );
        let results_x = text_x + prompt_total + gap_width;
        if results_x >= text_x + text_width {
            return;
        }
        let results_width = (text_x + text_width - results_x) as usize;
        let entries = self.folder_finder_entries();
        if entries.is_empty() {
            frame.render_widget(
                Paragraph::new("No matching folders").style(Style::default().fg(Color::DarkGray)),
                Rect::new(results_x, y, results_width as u16, 1),
            );
            return;
        }
        let selected = self.folder_index.min(entries.len() - 1);
        let selected_style = Style::default()
            .fg(Color::Yellow)
            .add_modifier(Modifier::BOLD);
        let normal_style = Style::default().fg(Color::White);
        let matched_style = Style::default()
            .fg(Color::Cyan)
            .add_modifier(Modifier::BOLD);
        let bracket_style = Style::default().fg(Color::Yellow);
        let sep_style = Style::default().fg(Color::DarkGray);
        let mut cells: Vec<(char, Style)> = Vec::new();
        let mut selected_start = 0usize;
        let mut selected_end = 0usize;
        for (index, entry) in entries.iter().enumerate() {
            if index > 0 {
                cells.push((' ', sep_style));
                cells.push((' ', sep_style));
            }
            let is_selected = index == selected;
            if is_selected {
                selected_start = cells.len();
                cells.push(('[', bracket_style));
            }
            for (char_index, ch) in entry.label.chars().enumerate() {
                let style = if entry.matched.contains(&char_index) {
                    matched_style
                } else if is_selected {
                    selected_style
                } else {
                    normal_style
                };
                cells.push((ch, style));
            }
            if is_selected {
                cells.push((']', bracket_style));
                selected_end = cells.len();
            }
        }
        if cells.len() <= results_width {
            let mut spans = Vec::new();
            push_styled_cells(&mut spans, &cells);
            frame.render_widget(
                Paragraph::new(Line::from(spans)),
                Rect::new(results_x, y, results_width as u16, 1),
            );
            return;
        }
        let capacity = results_width.saturating_sub(2);
        if capacity == 0 {
            return;
        }
        let selected_width = selected_end.saturating_sub(selected_start);
        let (start, end) = if selected_width <= capacity {
            let mut start = selected_start.saturating_sub((capacity - selected_width) / 2);
            if start + capacity < selected_end {
                start = selected_end - capacity;
            }
            let max_start = cells.len().saturating_sub(capacity);
            start = start.min(max_start).min(selected_start);
            (start, (start + capacity).min(cells.len()))
        } else {
            (selected_start, (selected_start + capacity).min(cells.len()))
        };
        let marker_style = Style::default()
            .fg(Color::Cyan)
            .add_modifier(Modifier::BOLD);
        let mut spans = Vec::new();
        if start > 0 {
            spans.push(Span::styled("<", marker_style));
        } else {
            spans.push(Span::raw(" "));
        }
        push_styled_cells(&mut spans, &cells[start..end]);
        if end < cells.len() {
            spans.push(Span::styled(">", marker_style));
        } else {
            spans.push(Span::raw(" "));
        }
        frame.render_widget(
            Paragraph::new(Line::from(spans)),
            Rect::new(results_x, y, results_width as u16, 1),
        );
    }

    fn draw_move_folder(&self, frame: &mut Frame, area: Rect) {
        let entries = self.move_folder_entries();
        let selected = if entries.is_empty() {
            0
        } else {
            self.move_folder_index.min(entries.len() - 1)
        };
        let options: Vec<String> =
            if let Err(error) = parse_folder_path(self.move_folder_input.trim()) {
                vec![format!("Invalid folder: {error}")]
            } else if entries.is_empty() {
                vec!["No matching folders; type a new relative folder path".to_string()]
            } else {
                entries.into_iter().map(|entry| entry.label).collect()
            };
        let prompt = format!("Move to> {}_", self.move_folder_input);
        self.draw_choice_bar(frame, area, &prompt, Color::Yellow, &options, selected);
    }

    fn draw_choice_bar(
        &self,
        frame: &mut Frame,
        area: Rect,
        prompt: &str,
        color: Color,
        options: &[String],
        selected: usize,
    ) {
        let margin = SIDE_MARGIN.min(area.width / 2);
        let text_width = area.width.saturating_sub(margin * 2);
        if text_width == 0 {
            return;
        }
        let text_x = area.x + margin;
        let y = area.y;
        let prompt_width = (prompt.chars().count() as u16).min(text_width);
        frame.render_widget(
            Paragraph::new(Span::styled(
                prompt.to_string(),
                Style::default().fg(color).add_modifier(Modifier::BOLD),
            )),
            Rect::new(text_x, y, prompt_width, 1),
        );
        let options_x = text_x + prompt_width + 1;
        if prompt_width >= text_width || options_x >= text_x + text_width {
            return;
        }
        let options_width = (text_x + text_width - options_x) as usize;
        if options.is_empty() {
            return;
        }
        let selected = selected.min(options.len() - 1);
        let selected_style = Style::default()
            .fg(Color::Black)
            .bg(color)
            .add_modifier(Modifier::BOLD);
        let normal_style = Style::default().fg(color);
        let bracket_style = Style::default().fg(color).add_modifier(Modifier::BOLD);
        let sep_style = Style::default().fg(Color::DarkGray);
        let mut cells: Vec<(char, Style)> = Vec::new();
        let mut selected_start = 0usize;
        let mut selected_end = 0usize;
        for (index, label) in options.iter().enumerate() {
            if index > 0 {
                cells.push((' ', sep_style));
                cells.push((' ', sep_style));
            }
            let is_selected = index == selected;
            if is_selected {
                selected_start = cells.len();
                cells.push(('[', bracket_style));
                for ch in label.chars() {
                    cells.push((ch, selected_style));
                }
                cells.push((']', bracket_style));
                selected_end = cells.len();
            } else {
                for ch in label.chars() {
                    cells.push((ch, normal_style));
                }
            }
        }
        if cells.len() <= options_width {
            let mut spans = Vec::new();
            push_styled_cells(&mut spans, &cells);
            frame.render_widget(
                Paragraph::new(Line::from(spans)),
                Rect::new(options_x, y, options_width as u16, 1),
            );
            return;
        }
        let capacity = options_width.saturating_sub(2);
        if capacity == 0 {
            return;
        }
        let selected_width = selected_end.saturating_sub(selected_start);
        let (start, end) = if selected_width <= capacity {
            let mut start = selected_start.saturating_sub((capacity - selected_width) / 2);
            if start + capacity < selected_end {
                start = selected_end - capacity;
            }
            let max_start = cells.len().saturating_sub(capacity);
            start = start.min(max_start).min(selected_start);
            (start, (start + capacity).min(cells.len()))
        } else {
            (selected_start, (selected_start + capacity).min(cells.len()))
        };
        let marker_style = Style::default().fg(color).add_modifier(Modifier::BOLD);
        let mut spans = Vec::new();
        if start > 0 {
            spans.push(Span::styled("<", marker_style));
        } else {
            spans.push(Span::raw(" "));
        }
        push_styled_cells(&mut spans, &cells[start..end]);
        if end < cells.len() {
            spans.push(Span::styled(">", marker_style));
        } else {
            spans.push(Span::raw(" "));
        }
        frame.render_widget(
            Paragraph::new(Line::from(spans)),
            Rect::new(options_x, y, options_width as u16, 1),
        );
    }

    fn draw_delete_menu(&self, frame: &mut Frame, area: Rect) {
        let options: Vec<String> = DELETE_MENU_ENTRIES
            .iter()
            .map(|entry| (*entry).to_string())
            .collect();
        let prompt = format!("Delete {}>", self.delete_menu_targets.len());
        self.draw_choice_bar(
            frame,
            area,
            &prompt,
            Color::Red,
            &options,
            self.delete_menu_index,
        );
    }

    fn draw_online_menu(&self, frame: &mut Frame, area: Rect) {
        let options = [
            "Clipboard history URLs (multi-select)".to_string(),
            "Paste URL list (multiline)".to_string(),
        ];
        self.draw_choice_bar(
            frame,
            area,
            "Import>",
            Color::Yellow,
            &options,
            self.online_menu_index.min(options.len().saturating_sub(1)),
        );
    }

    fn draw_filter_menu(&self, frame: &mut Frame, area: Rect) {
        let options = self.filter_menu_entries();
        self.draw_choice_bar(
            frame,
            area,
            "Filter>",
            Color::Magenta,
            &options,
            self.filter_menu_index.min(options.len().saturating_sub(1)),
        );
    }

    fn draw_url_picker(&self, frame: &mut Frame, area: Rect) {
        let Some(picker) = self.online_url_picker.as_ref() else {
            return;
        };
        let single = picker.edit_key.is_some();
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
        let window = 12usize;
        let mut shown = 0usize;
        if filtered.is_empty() {
            lines.push(Line::from(Span::styled(
                "No matching clipboard URLs",
                Style::default().fg(Color::Gray),
            )));
        } else {
            let count_label = if single {
                format!("{} matching URL(s)", filtered.len())
            } else {
                format!(
                    "{} matching URL(s) | {} marked",
                    filtered.len(),
                    picker.marked.len()
                )
            };
            lines.push(Line::from(Span::styled(
                count_label,
                Style::default().fg(Color::Gray),
            )));
            let start = selected
                .saturating_sub(window / 2)
                .min(filtered.len().saturating_sub(window));
            let end = (start + window).min(filtered.len());
            for (position, global_index) in filtered.iter().enumerate().take(end).skip(start) {
                let is_current = position == selected;
                let is_marked = !single && picker.marked.contains(global_index);
                let marker = if is_current { ">" } else { " " };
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
                let label = if single {
                    format!("{marker} {url}")
                } else {
                    let check = if is_marked { "[x]" } else { "[ ]" };
                    format!("{marker} {check} {url}")
                };
                lines.push(Line::from(Span::styled(label, style)));
                shown += 1;
            }
        }
        for _ in shown..window {
            lines.push(Line::from(""));
        }
        lines.push(Line::from(""));
        let hint = if single {
            "Enter: use URL  Esc: cancel"
        } else {
            "Space: mark  Enter: import current/marked  Ctrl+A: mark shown  Esc: cancel"
        };
        lines.push(Line::from(Span::styled(
            hint,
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
        let window = 18usize;
        let start = total.saturating_sub(window);
        let mut shown = 0usize;
        for (offset, line) in raw_lines.iter().enumerate().skip(start) {
            if offset + 1 == total {
                lines.push(Line::from(format!("{line}_")));
            } else {
                lines.push(Line::from((*line).to_string()));
            }
            shown += 1;
        }
        for _ in shown..window {
            lines.push(Line::from(""));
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
        let options: Vec<String> = online::DOWNLOAD_QUALITY_PRESETS
            .iter()
            .map(|height| online::quality_label(*height))
            .collect();
        let destinations: Vec<PathBuf> = popup
            .targets
            .iter()
            .map(|target| download_destination(&self.config, target.folder.as_deref()))
            .collect();
        let prompt = format!(
            "Download {} -> {}>",
            popup.targets.len(),
            summarize_destinations(&destinations)
        );
        self.draw_choice_bar(
            frame,
            area,
            &prompt,
            Color::Cyan,
            &options,
            popup.quality_index,
        );
    }

    fn info_lines(&self) -> Vec<Line<'static>> {
        let mut lines: Vec<Line> = Vec::new();
        if let Some(video) = self.items.get(self.current) {
            lines.push(Line::from(format!(
                "Title:       {}",
                video.display_title()
            )));
            if let Some(url) = video
                .url
                .as_deref()
                .map(str::trim)
                .filter(|url| !url.is_empty())
            {
                lines.push(Line::from(format!("URL:         {url}")));
            }
            if let Some(duration) = video.duration {
                lines.push(Line::from(format!(
                    "Duration:    {}",
                    media::format_duration(duration)
                )));
            }
            if let (Some(width), Some(height)) = (video.width, video.height) {
                lines.push(Line::from(format!("Resolution:  {width}x{height}")));
            }
            if let Some(size) = video.size {
                lines.push(Line::from(format!(
                    "Size:        {}",
                    format_file_size(size)
                )));
            }
            lines.push(Line::from(format!(
                "Folder:      {}",
                video
                    .folder
                    .as_deref()
                    .filter(|folder| !folder.trim().is_empty())
                    .unwrap_or("(Videos root)")
            )));
            lines.push(Line::from(format!(
                "Updated:     {}",
                format_relative_time(video.updated_at, now_unix())
            )));
            for location in &video.locations {
                let state = if Path::new(&location.path).is_file() {
                    ""
                } else {
                    " (missing)"
                };
                lines.push(Line::from(format!("File:        {}{state}", location.path)));
            }
            if video.locations.is_empty()
                && video
                    .url
                    .as_deref()
                    .map(str::trim)
                    .is_none_or(str::is_empty)
            {
                lines.push(Line::from("File:        (none)"));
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
                KeyCode::Tab if !alt && !ctrl => {
                    self.move_folder_finder(if shift { -1 } else { 1 });
                }
                KeyCode::BackTab if !alt && !ctrl => self.move_folder_finder(-1),
                KeyCode::Up if !alt && !ctrl => self.move_folder_finder(-1),
                KeyCode::Down if !alt && !ctrl => self.move_folder_finder(1),
                KeyCode::Char('p') if ctrl && !alt => self.move_folder_finder(-1),
                KeyCode::Char('n') if ctrl && !alt => self.move_folder_finder(1),
                KeyCode::Left if !alt && !ctrl => {
                    let length = self.search_input.chars().count();
                    self.search_cursor = self.search_cursor.min(length).saturating_sub(1);
                }
                KeyCode::Right if !alt && !ctrl => {
                    let length = self.search_input.chars().count();
                    self.search_cursor = (self.search_cursor.min(length) + 1).min(length);
                }
                KeyCode::Home if !alt && !ctrl => self.search_cursor = 0,
                KeyCode::End if !alt && !ctrl => {
                    self.search_cursor = self.search_input.chars().count();
                }
                KeyCode::Backspace => {
                    let length = self.search_input.chars().count();
                    let cursor = self.search_cursor.min(length);
                    if cursor > 0 {
                        let before = FolderFilter::parse(&self.search_input).folder;
                        let start = byte_index_for_char(&self.search_input, cursor - 1);
                        let end = byte_index_for_char(&self.search_input, cursor);
                        self.search_input.replace_range(start..end, "");
                        self.search_cursor = cursor - 1;
                        if FolderFilter::parse(&self.search_input).folder != before {
                            self.folder_index = 0;
                        }
                    }
                }
                KeyCode::Char('u') if ctrl && !alt => {
                    self.search_input.clear();
                    self.search_cursor = 0;
                    self.folder_index = 0;
                }
                KeyCode::Char(c) if !ctrl && !alt => {
                    let before = FolderFilter::parse(&self.search_input).folder;
                    let length = self.search_input.chars().count();
                    let cursor = self.search_cursor.min(length);
                    let at = byte_index_for_char(&self.search_input, cursor);
                    self.search_input.insert(at, c);
                    self.search_cursor = cursor + 1;
                    if FolderFilter::parse(&self.search_input).folder != before {
                        self.folder_index = 0;
                    }
                }
                _ => {}
            }
            return;
        }
        if self.create_open {
            match key.code {
                KeyCode::Esc => {
                    self.cancel_create_video();
                }
                KeyCode::Enter if !alt && !ctrl => {
                    self.submit_create_step();
                }
                KeyCode::Left if !alt && !ctrl => {
                    let length = self.create_input.chars().count();
                    self.create_cursor = self.create_cursor.min(length).saturating_sub(1);
                }
                KeyCode::Right if !alt && !ctrl => {
                    let length = self.create_input.chars().count();
                    self.create_cursor = (self.create_cursor.min(length) + 1).min(length);
                }
                KeyCode::Home if !alt && !ctrl => {
                    self.create_cursor = 0;
                }
                KeyCode::End if !alt && !ctrl => {
                    self.create_cursor = self.create_input.chars().count();
                }
                KeyCode::Backspace => {
                    let length = self.create_input.chars().count();
                    let cursor = self.create_cursor.min(length);
                    if cursor > 0 {
                        let start = byte_index_for_char(&self.create_input, cursor - 1);
                        let end = byte_index_for_char(&self.create_input, cursor);
                        self.create_input.replace_range(start..end, "");
                        self.create_cursor = cursor - 1;
                    }
                }
                KeyCode::Char('u') | KeyCode::Char('U') if ctrl && !alt => {
                    self.create_input.clear();
                    self.create_cursor = 0;
                }
                KeyCode::Char(c) if !ctrl && !alt => {
                    let length = self.create_input.chars().count();
                    let cursor = self.create_cursor.min(length);
                    let at = byte_index_for_char(&self.create_input, cursor);
                    self.create_input.insert(at, c);
                    self.create_cursor = cursor + 1;
                }
                _ => {}
            }
            return;
        }
        if self.edit_field.is_some() {
            let field = self.edit_field;
            match key.code {
                KeyCode::Esc => {
                    self.cancel_edit_input();
                    return;
                }
                KeyCode::Enter if !alt && !ctrl => {
                    match field {
                        Some(EditField::Title) => self.commit_edit_title(),
                        Some(EditField::Url) => self.commit_edit_url(),
                        None => {}
                    }
                    return;
                }
                KeyCode::Left if !alt && !ctrl => {
                    let length = self.edit_input.chars().count();
                    self.edit_cursor = self.edit_cursor.min(length).saturating_sub(1);
                    return;
                }
                KeyCode::Right if !alt && !ctrl => {
                    let length = self.edit_input.chars().count();
                    self.edit_cursor = (self.edit_cursor.min(length) + 1).min(length);
                    return;
                }
                KeyCode::Home if !alt && !ctrl => {
                    self.edit_cursor = 0;
                    return;
                }
                KeyCode::End if !alt && !ctrl => {
                    self.edit_cursor = self.edit_input.chars().count();
                    return;
                }
                KeyCode::Backspace => {
                    let length = self.edit_input.chars().count();
                    let cursor = self.edit_cursor.min(length);
                    if cursor > 0 {
                        let start = byte_index_for_char(&self.edit_input, cursor - 1);
                        let end = byte_index_for_char(&self.edit_input, cursor);
                        self.edit_input.replace_range(start..end, "");
                        self.edit_cursor = cursor - 1;
                    }
                    return;
                }
                KeyCode::Char('u') | KeyCode::Char('U') if ctrl && !alt => {
                    self.edit_input.clear();
                    self.edit_cursor = 0;
                    return;
                }
                KeyCode::Char(c) if !ctrl && !alt => {
                    let length = self.edit_input.chars().count();
                    let cursor = self.edit_cursor.min(length);
                    let at = byte_index_for_char(&self.edit_input, cursor);
                    self.edit_input.insert(at, c);
                    self.edit_cursor = cursor + 1;
                    return;
                }
                _ => {
                    return;
                }
            }
        }
        if self.edit_url_menu_open {
            let count = self.edit_url_menu_entries().len().max(1);
            match key.code {
                KeyCode::Left | KeyCode::Up | KeyCode::Char('k') | KeyCode::Char('h')
                    if !alt && !ctrl =>
                {
                    self.edit_url_menu_index = (self.edit_url_menu_index + count - 1) % count;
                }
                KeyCode::Right | KeyCode::Down | KeyCode::Char('j') | KeyCode::Char('l')
                    if !alt && !ctrl =>
                {
                    self.edit_url_menu_index = (self.edit_url_menu_index + 1) % count;
                }
                KeyCode::Tab if !alt && !ctrl => {
                    self.edit_url_menu_index =
                        (self.edit_url_menu_index + if shift { count - 1 } else { 1 }) % count;
                }
                KeyCode::BackTab if !alt && !ctrl => {
                    self.edit_url_menu_index = (self.edit_url_menu_index + count - 1) % count;
                }
                KeyCode::Enter | KeyCode::Char(' ') if !alt && !ctrl => {
                    let option = self.edit_url_menu_index.min(count - 1);
                    self.choose_edit_url_menu(option);
                }
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('Q') => {
                    self.cancel_edit_url_menu();
                }
                _ => {}
            }
            return;
        }
        if self.edit_menu_open {
            let count = self.edit_menu_entries().len().max(1);
            match key.code {
                KeyCode::Left | KeyCode::Up | KeyCode::Char('k') | KeyCode::Char('h')
                    if !alt && !ctrl =>
                {
                    self.edit_menu_index = (self.edit_menu_index + count - 1) % count;
                }
                KeyCode::Right | KeyCode::Down | KeyCode::Char('j') | KeyCode::Char('l')
                    if !alt && !ctrl =>
                {
                    self.edit_menu_index = (self.edit_menu_index + 1) % count;
                }
                KeyCode::Tab if !alt && !ctrl => {
                    self.edit_menu_index =
                        (self.edit_menu_index + if shift { count - 1 } else { 1 }) % count;
                }
                KeyCode::BackTab if !alt && !ctrl => {
                    self.edit_menu_index = (self.edit_menu_index + count - 1) % count;
                }
                KeyCode::Enter | KeyCode::Char(' ') if !alt && !ctrl => {
                    let option = self.edit_menu_index.min(count - 1);
                    self.choose_edit_menu(option);
                }
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('Q') => {
                    self.cancel_edit();
                }
                _ => {}
            }
            return;
        }
        if self.move_folder_open {
            match key.code {
                KeyCode::Esc => self.cancel_move_folder(),
                KeyCode::Enter if !alt && !ctrl => self.commit_move_folder(),
                KeyCode::Up | KeyCode::Left if !alt && !ctrl => self.move_folder_cursor(-1),
                KeyCode::Down | KeyCode::Right if !alt && !ctrl => self.move_folder_cursor(1),
                KeyCode::Tab if !alt && !ctrl => {
                    self.move_folder_cursor(if shift { -1 } else { 1 });
                }
                KeyCode::BackTab if !alt && !ctrl => self.move_folder_cursor(-1),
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
        if self.delete_menu_open {
            let count = DELETE_MENU_ENTRIES.len();
            match key.code {
                KeyCode::Left | KeyCode::Up | KeyCode::Char('k') | KeyCode::Char('h')
                    if !alt && !ctrl =>
                {
                    self.delete_menu_index = (self.delete_menu_index + count - 1) % count;
                }
                KeyCode::Right | KeyCode::Down | KeyCode::Char('j') | KeyCode::Char('l')
                    if !alt && !ctrl =>
                {
                    self.delete_menu_index = (self.delete_menu_index + 1) % count;
                }
                KeyCode::Tab if !alt && !ctrl => {
                    self.delete_menu_index =
                        (self.delete_menu_index + if shift { count - 1 } else { 1 }) % count;
                }
                KeyCode::BackTab if !alt && !ctrl => {
                    self.delete_menu_index = (self.delete_menu_index + count - 1) % count;
                }
                KeyCode::Enter | KeyCode::Char(' ') if !alt && !ctrl => {
                    let option = self.delete_menu_index.min(count - 1);
                    self.choose_delete_menu(option);
                }
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('Q') => {
                    self.cancel_delete_menu();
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

        if self.filter_menu_open {
            let count = FILTER_MENU_ENTRIES;
            match key.code {
                KeyCode::Char(c) if alt && !ctrl && c.eq_ignore_ascii_case(&'f') => {
                    self.cancel_filter_menu();
                }
                KeyCode::Left | KeyCode::Up | KeyCode::Char('k') | KeyCode::Char('h')
                    if !alt && !ctrl =>
                {
                    self.filter_menu_index = (self.filter_menu_index + count - 1) % count;
                }
                KeyCode::Right | KeyCode::Down | KeyCode::Char('j') | KeyCode::Char('l')
                    if !alt && !ctrl =>
                {
                    self.filter_menu_index = (self.filter_menu_index + 1) % count;
                }
                KeyCode::Tab if !alt && !ctrl => {
                    self.filter_menu_index =
                        (self.filter_menu_index + if shift { count - 1 } else { 1 }) % count;
                }
                KeyCode::BackTab if !alt && !ctrl => {
                    self.filter_menu_index = (self.filter_menu_index + count - 1) % count;
                }
                KeyCode::Enter | KeyCode::Char(' ') if !alt && !ctrl => {
                    let option = self.filter_menu_index.min(count - 1);
                    self.toggle_filter_option(option);
                }
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('Q') => {
                    self.cancel_filter_menu();
                }
                _ => {}
            }
            return;
        }
        if self.online_menu_open {
            let count = 2usize;
            match key.code {
                KeyCode::Left | KeyCode::Up | KeyCode::Char('k') | KeyCode::Char('h')
                    if !alt && !ctrl =>
                {
                    self.online_menu_index = (self.online_menu_index + count - 1) % count;
                }
                KeyCode::Right | KeyCode::Down | KeyCode::Char('j') | KeyCode::Char('l')
                    if !alt && !ctrl =>
                {
                    self.online_menu_index = (self.online_menu_index + 1) % count;
                }
                KeyCode::Tab if !alt && !ctrl => {
                    self.online_menu_index =
                        (self.online_menu_index + if shift { count - 1 } else { 1 }) % count;
                }
                KeyCode::BackTab if !alt && !ctrl => {
                    self.online_menu_index = (self.online_menu_index + count - 1) % count;
                }
                KeyCode::Enter | KeyCode::Char(' ') if !alt && !ctrl => {
                    let option = self.online_menu_index.min(count - 1);
                    self.choose_online_menu(option);
                }
                KeyCode::Esc | KeyCode::Char('q') | KeyCode::Char('Q') => {
                    self.online_menu_open = false;
                    self.online_menu_index = 0;
                    self.status = "URL import cancelled".to_string();
                }
                _ => {}
            }
            return;
        }
        if self.online_url_picker.is_some() {
            let mut close = false;
            let mut import_urls: Option<Vec<String>> = None;
            let mut edit_selection: Option<(String, String)> = None;
            if let Some(picker) = self.online_url_picker.as_mut() {
                let single = picker.edit_key.is_some();
                match key.code {
                    KeyCode::Esc => close = true,
                    KeyCode::Enter if !alt && !ctrl => {
                        let filtered = picker.filtered();
                        if single {
                            if let Some(key) = picker.edit_key.clone() {
                                if let Some(index) =
                                    filtered.get(picker.index.min(filtered.len().saturating_sub(1)))
                                {
                                    if let Some(url) = picker.urls.get(*index).cloned() {
                                        edit_selection = Some((key, url));
                                    }
                                }
                            }
                        } else {
                            let selected: Vec<usize> = if picker.marked.is_empty() {
                                if filtered.is_empty() {
                                    Vec::new()
                                } else {
                                    vec![filtered[picker.index.min(filtered.len() - 1)]]
                                }
                            } else {
                                let mut indices: Vec<usize> =
                                    picker.marked.iter().copied().collect();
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
                    KeyCode::Char(' ') if !alt && !ctrl && !single => {
                        let filtered = picker.filtered();
                        if !filtered.is_empty() {
                            let index = filtered[picker.index.min(filtered.len() - 1)];
                            if !picker.marked.insert(index) {
                                picker.marked.remove(&index);
                            }
                        }
                    }
                    KeyCode::Char(' ') if !alt && !ctrl && single => {}
                    KeyCode::Char('a') | KeyCode::Char('A') if ctrl && !alt && !single => {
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
            } else if let Some((key, url)) = edit_selection {
                self.online_url_picker = None;
                self.needs_clear = true;
                self.commit_clipboard_url(&key, &url);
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
                    KeyCode::Left | KeyCode::Up | KeyCode::Char('k') | KeyCode::Char('h')
                        if !alt && !ctrl =>
                    {
                        popup.quality_index =
                            (popup.quality_index + quality_count - 1) % quality_count;
                    }
                    KeyCode::Right | KeyCode::Down | KeyCode::Char('j') | KeyCode::Char('l')
                        if !alt && !ctrl =>
                    {
                        popup.quality_index = (popup.quality_index + 1) % quality_count;
                    }
                    KeyCode::Tab if !alt && !ctrl => {
                        popup.quality_index = (popup.quality_index
                            + if shift { quality_count - 1 } else { 1 })
                            % quality_count;
                    }
                    KeyCode::BackTab if !alt && !ctrl => {
                        popup.quality_index =
                            (popup.quality_index + quality_count - 1) % quality_count;
                    }
                    _ => {}
                }
            }
            if cancel {
                self.download_popup = None;
                self.status = "Download cancelled".to_string();
            } else if submit {
                if let Some(popup) = self.download_popup.take() {
                    self.start_downloads(popup);
                }
            }
            return;
        }

        if self.music_mode {
            match key.code {
                KeyCode::Tab if !alt && !ctrl => {
                    self.toggle_music_mode();
                    return;
                }
                KeyCode::Enter if !alt && !ctrl => {
                    self.start_music();
                    return;
                }
                KeyCode::Char('a') if !alt && !ctrl => {
                    self.music_add();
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
                KeyCode::Char('r') if !alt && !ctrl => {
                    self.music_toggle_random();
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
                KeyCode::Char('+') | KeyCode::Char('=') if !alt && !ctrl => {
                    self.music_volume(5);
                    return;
                }
                KeyCode::Char('-') if !alt && !ctrl => {
                    self.music_volume(-5);
                    return;
                }
                KeyCode::Char(c) if alt && !ctrl && c.is_ascii_digit() => {
                    self.music_jump_queue_digit(area, c.to_digit(10).unwrap_or(0) as usize);
                    return;
                }
                KeyCode::Char(c) if alt && !ctrl && c.eq_ignore_ascii_case(&'j') => {
                    self.music_scroll_queue(area, 1);
                    return;
                }
                KeyCode::Char(c) if alt && !ctrl && c.eq_ignore_ascii_case(&'k') => {
                    self.music_scroll_queue(area, -1);
                    return;
                }
                KeyCode::Char(',') if !alt && !ctrl => {
                    self.music_seek(-5.0);
                    return;
                }
                KeyCode::Char('.') if !alt && !ctrl => {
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
            KeyCode::Char(c)
                if !alt
                    && !ctrl
                    && c.eq_ignore_ascii_case(&'h')
                    && (shift || c.is_ascii_uppercase()) =>
            {
                self.move_page(area, -1);
            }
            KeyCode::Char(c)
                if !alt
                    && !ctrl
                    && c.eq_ignore_ascii_case(&'l')
                    && (shift || c.is_ascii_uppercase()) =>
            {
                self.move_page(area, 1);
            }
            KeyCode::Char(c) if alt && !ctrl => {
                if c.eq_ignore_ascii_case(&'f') {
                    self.open_filter_menu();
                } else if c.eq_ignore_ascii_case(&'t') {
                    self.cycle_overlay();
                } else if c == '+' || c == '=' {
                    self.change_rows(area, 1);
                } else if c == '-' {
                    self.change_rows(area, -1);
                }
            }
            KeyCode::Char(c)
                if !alt
                    && !ctrl
                    && c.eq_ignore_ascii_case(&'y')
                    && (shift || c.is_ascii_uppercase()) =>
            {
                self.copy_current_path();
            }
            KeyCode::Char(c)
                if !alt
                    && !ctrl
                    && c.eq_ignore_ascii_case(&'d')
                    && (shift || c.is_ascii_uppercase()) =>
            {
                self.open_delete_menu();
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
            KeyCode::Char(c)
                if !alt
                    && !ctrl
                    && c.eq_ignore_ascii_case(&'e')
                    && (shift || c.is_ascii_uppercase()) =>
            {
                self.open_create_video();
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
                's' => self.start_scan(),
                'I' => self.open_online_menu(),
                'e' => self.open_edit_menu(),
                'U' => self.open_download_popup(),
                'M' => self.open_move_folder(),
                'i' => self.open_info(),
                '?' => self.open_help(),
                '/' => self.open_search(),
                'y' => self.copy_current_url(),
                'd' => self.hide_current(),
                'q' => self.should_quit = true,
                _ => {}
            },
            KeyCode::Tab if !alt && !ctrl => self.toggle_music_mode(),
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
        self.clear_status();
        if self.items.is_empty() {
            return;
        }
        let cols = self.metrics(area).cols;
        if self.current % cols > 0 {
            self.current -= 1;
        }
    }

    fn move_right(&mut self, area: Rect) {
        self.clear_status();
        if self.items.is_empty() {
            return;
        }
        let cols = self.metrics(area).cols;
        if self.current % cols + 1 < cols && self.current + 1 < self.items.len() {
            self.current += 1;
        }
    }

    fn move_up(&mut self, area: Rect) {
        self.clear_status();
        let metrics = self.metrics(area);
        let cols = metrics.cols.max(1);
        let page_start = self.top_row.saturating_mul(cols);
        if self.current >= page_start.saturating_add(cols) {
            self.current -= cols;
        }
    }

    fn move_down(&mut self, area: Rect) {
        self.clear_status();
        let metrics = self.metrics(area);
        let cols = metrics.cols.max(1);
        let page_end = (self.top_row + metrics.rows.max(1)).saturating_mul(cols);
        let next = self.current.saturating_add(cols);
        if next < self.items.len() && next < page_end {
            self.current = next;
        }
    }

    fn move_page(&mut self, area: Rect, delta: isize) {
        self.clear_status();
        if self.items.is_empty() {
            return;
        }
        let metrics = self.metrics(area);
        let page_size = metrics.cols.max(1) * metrics.rows.max(1);
        let max_page = (self.items.len() - 1) / page_size;
        let current_page = self.current / page_size;
        let target = if delta >= 0 {
            current_page.saturating_add(delta as usize).min(max_page)
        } else {
            current_page.saturating_sub((-delta) as usize)
        };
        if target == current_page {
            return;
        }
        self.current = target.saturating_mul(page_size);
        self.top_row = target.saturating_mul(metrics.rows);
        self.needs_clear = true;
    }

    fn change_rows(&mut self, area: Rect, delta: i32) {
        let current = self.metrics(area).rows;
        let max = self.max_grid_rows(area).max(1);
        let new = if delta >= 0 {
            current.saturating_add(delta as usize).min(max)
        } else {
            current.saturating_sub((-delta) as usize).max(1)
        };
        if new == current {
            return;
        }
        self.grid_rows = new;
        self.needs_clear = true;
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

    fn folder_finder_entries(&self) -> Vec<FolderFinderEntry> {
        let parsed = FolderFilter::parse(&self.search_input);
        let needle = parsed.folder.trim().to_lowercase();
        if needle.is_empty() {
            let mut entries = Vec::with_capacity(self.folders.len() + 1);
            entries.push(FolderFinderEntry {
                label: "(all folders)".to_string(),
                folder: String::new(),
                matched: Vec::new(),
                prefix: false,
                start: 0,
                span: 0,
            });
            entries.extend(self.folders.iter().map(|folder| FolderFinderEntry {
                label: folder.clone(),
                folder: folder.clone(),
                matched: Vec::new(),
                prefix: false,
                start: 0,
                span: 0,
            }));
            return entries;
        }
        let mut entries: Vec<FolderFinderEntry> = self
            .folders
            .iter()
            .filter_map(|folder| {
                let (matched, prefix, start, span) = fuzzy_match_positions(folder, &needle)?;
                Some(FolderFinderEntry {
                    label: folder.clone(),
                    folder: folder.clone(),
                    matched,
                    prefix,
                    start,
                    span,
                })
            })
            .collect();
        entries.sort_by(|a, b| {
            (
                !a.prefix,
                a.start,
                a.span,
                a.label.chars().count(),
                &a.folder,
            )
                .cmp(&(
                    !b.prefix,
                    b.start,
                    b.span,
                    b.label.chars().count(),
                    &b.folder,
                ))
        });
        entries
    }

    fn open_search(&mut self) {
        self.search_input.clear();
        self.search_cursor = 0;
        self.folder_index = 0;
        self.search_open = true;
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
        self.search_cursor = 0;
        self.folder_index = 0;
    }

    fn commit_folder_finder(&mut self) {
        let entries = self.folder_finder_entries();
        if entries.is_empty() {
            self.status = "No folders match".to_string();
            return;
        }
        let selected = entries[self.folder_index.min(entries.len() - 1)]
            .folder
            .clone();
        let typed = FolderFilter::parse(&self.search_input);
        let filter = FolderFilter {
            folder: selected,
            terms: typed.terms,
        };
        let new_query = filter.to_filter_string();
        let filter_changed = new_query.to_lowercase() != self.query.trim().to_lowercase();
        self.search_open = false;
        self.search_input.clear();
        self.search_cursor = 0;
        self.folder_index = 0;
        if !filter_changed {
            return;
        }
        self.query = new_query;
        self.current = 0;
        self.top_row = 0;
        self.needs_clear = true;
        match self.refresh() {
            Ok(()) => {
                let active = FolderFilter::parse(&self.query);
                self.status = if active.is_empty() {
                    format!("Showing all {} video(s)", self.items.len())
                } else if active.terms.is_empty() {
                    format!(
                        "Folder \"{}\": {} video(s)",
                        active.folder,
                        self.items.len()
                    )
                } else {
                    format!(
                        "Filter \"{}\": {} video(s)",
                        active.to_filter_string(),
                        self.items.len()
                    )
                };
            }
            Err(error) => {
                self.status = format!("Refresh failed: {error:#}");
            }
        }
    }

    fn copy_current_url(&mut self) {
        let Some(video) = self.items.get(self.current) else {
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
        match online::write_clipboard(url) {
            Ok(()) => self.status = format!("Copied URL: {url}"),
            Err(error) => {
                self.status = format!("Clipboard failed: {}", first_line(&format!("{error:#}")));
            }
        }
    }

    fn copy_current_path(&mut self) {
        let Some(video) = self.items.get(self.current) else {
            self.status = "No video selected".to_string();
            return;
        };
        let Some(path) = video.existing_local_path() else {
            self.status = format!("No local path for {}", video.display_title());
            return;
        };
        let path = normalize_local_path(path);
        match online::write_clipboard(&path) {
            Ok(()) => self.status = format!("Copied path: {path}"),
            Err(error) => {
                self.status = format!("Clipboard failed: {}", first_line(&format!("{error:#}")));
            }
        }
    }

    fn open_delete_menu(&mut self) {
        let keys: Vec<String> = if self.marked.is_empty() {
            self.items
                .get(self.current)
                .map(|video| vec![video.key.clone()])
                .unwrap_or_default()
        } else {
            self.items
                .iter()
                .filter(|video| self.marked.contains(&video.key))
                .map(|video| video.key.clone())
                .collect()
        };
        if keys.is_empty() {
            self.status = "No video selected to delete".to_string();
            return;
        }
        self.delete_menu_targets = keys;
        self.delete_menu_open = true;
        self.delete_menu_index = 0;
    }

    fn cancel_delete_menu(&mut self) {
        self.delete_menu_open = false;
        self.delete_menu_index = 0;
        self.delete_menu_targets.clear();
        self.status = "Delete cancelled".to_string();
    }

    fn choose_delete_menu(&mut self, option: usize) {
        let keys = std::mem::take(&mut self.delete_menu_targets);
        self.delete_menu_open = false;
        self.delete_menu_index = 0;
        self.needs_clear = true;
        if option >= 3 {
            self.status = "Delete cancelled".to_string();
            return;
        }
        let delete_metadata = option != 2;
        let delete_content = option != 1;
        let mut metadata_deleted = 0usize;
        let mut content_videos = 0usize;
        let mut files_removed = 0usize;
        let mut succeeded_keys = Vec::new();
        let mut failures: Vec<String> = Vec::new();
        for key in keys {
            let video = match self.lib.get_video(&key) {
                Ok(Some(video)) => video,
                Ok(None) => {
                    failures.push(format!("{key}: record not found"));
                    continue;
                }
                Err(error) => {
                    failures.push(format!("{key}: {error:#}"));
                    continue;
                }
            };
            let mut content_failed = false;
            if delete_content {
                for location in &video.locations {
                    match std::fs::remove_file(&location.path) {
                        Ok(()) => files_removed += 1,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                        Err(error) => {
                            content_failed = true;
                            failures.push(format!("{}: {}", location.path, error));
                            continue;
                        }
                    }
                    if let Err(error) = self.lib.remove_location(&key, &location.path) {
                        content_failed = true;
                        failures.push(format!("{}: {error:#}", location.path));
                    }
                }
                if !content_failed {
                    content_videos += 1;
                }
            }
            if delete_metadata {
                if delete_content && content_failed {
                    continue;
                }
                if let Some(thumb) = video.thumb_path.as_deref() {
                    let path = self.config.thumb_file(thumb);
                    match std::fs::remove_file(&path) {
                        Ok(()) => {}
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                        Err(_) => {}
                    }
                }
                match self.lib.delete_video(&key) {
                    Ok(true) => {
                        metadata_deleted += 1;
                        self.hidden.remove(&key);
                        self.thumbs.remove(&key);
                        self.failed_thumbs.remove(&key);
                        succeeded_keys.push(key);
                    }
                    Ok(false) => failures.push(format!("{key}: record not found")),
                    Err(error) => failures.push(format!("{key}: {error:#}")),
                }
            } else if !content_failed {
                succeeded_keys.push(key);
            }
        }
        for key in &succeeded_keys {
            self.marked.remove(key);
        }
        if let Err(error) = self.refresh() {
            self.status = format!("Refresh failed: {error:#}");
            return;
        }
        let mut status = match option {
            0 => format!(
                "Deleted {metadata_deleted} video(s), removed {files_removed} local file(s)"
            ),
            1 => format!("Removed metadata for {metadata_deleted} video(s)"),
            2 => format!("Removed {files_removed} local file(s) from {content_videos} video(s)"),
            _ => "Delete cancelled".to_string(),
        };
        if let Some(first) = failures.first() {
            status.push_str(&format!(
                ", {} failed ({})",
                failures.len(),
                first_line(first)
            ));
        }
        self.status = status;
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

        let mut entries: Vec<PlayEntry> = Vec::new();
        let mut missing = 0usize;
        let mut online_count = 0usize;
        for video in &targets {
            if let Some(path) = video.existing_local_path() {
                let cover = video
                    .thumb_path
                    .as_deref()
                    .map(|name| self.config.thumb_file(name))
                    .filter(|path| path.is_file());
                entries.push(PlayEntry {
                    key: video.key.clone(),
                    path: path.to_string(),
                    cover,
                });
            } else if let Some(url) = video
                .url
                .as_deref()
                .map(str::trim)
                .filter(|url| !url.is_empty())
            {
                entries.push(PlayEntry {
                    key: video.key.clone(),
                    path: url.to_string(),
                    cover: None,
                });
                online_count += 1;
            } else {
                missing += 1;
            }
        }
        if entries.is_empty() {
            self.status = "No local file or URL to play".to_string();
            return;
        }
        let paths: Vec<String> = entries.iter().map(|entry| entry.path.clone()).collect();
        let ytdl_format = online::playback_format_selector(self.config.max_playback_height);

        let spawn = |arguments: &[String], cover: Option<&Path>| -> std::io::Result<Child> {
            let mut command = Command::new("mpv");
            command
                .arg("--no-terminal")
                .arg("--ytdl=yes")
                .arg(format!("--ytdl-format={ytdl_format}"));
            if let Some(cover) = cover {
                command
                    .arg("--audio-display=external-first")
                    .arg(format!("--cover-art-files={}", cover.display()));
            }
            command.arg("--");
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
            for entry in &entries {
                match spawn(std::slice::from_ref(&entry.path), entry.cover.as_deref()) {
                    Ok(child) => {
                        self.players.push(Player {
                            child,
                            keys: vec![entry.key.clone()],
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
            let cover = (entries.len() == 1)
                .then(|| entries[0].cover.as_deref())
                .flatten();
            match spawn(&paths, cover) {
                Ok(child) => {
                    self.players.push(Player {
                        child,
                        keys: entries
                            .iter()
                            .map(|entry| entry.key.clone())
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
        } else {
            self.marked.clear();
            if missing > 0 {
                self.status
                    .push_str(&format!(" ({missing} skipped: no local file or URL)"));
            }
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

    fn save_active_mode_state(&mut self) {
        let snapshot = ModeStateSnapshot {
            query: self.query.clone(),
            marked: self.marked.clone(),
            current_key: self.items.get(self.current).map(|video| video.key.clone()),
            top_row: self.top_row,
            filters: self.filters,
        };
        if self.music_mode {
            self.saved_music_state = Some(snapshot);
        } else {
            self.saved_video_state = Some(snapshot);
        }
    }

    fn restore_active_mode_state(&mut self) {
        let snapshot = if self.music_mode {
            self.saved_music_state.take()
        } else {
            self.saved_video_state.take()
        };
        let (query, marked, current_key, top_row, filters) = match snapshot {
            Some(state) => (
                state.query,
                state.marked,
                state.current_key,
                state.top_row,
                state.filters,
            ),
            None => (
                if self.music_mode {
                    MUSIC_DEFAULT_FOLDER.to_string()
                } else {
                    VIDEO_DEFAULT_FILTER.to_string()
                },
                HashSet::new(),
                None,
                0,
                VideoFilters::default(),
            ),
        };
        self.query = query;
        self.marked = marked;
        self.top_row = top_row;
        self.filters = filters;
        self.current = 0;
        if let Err(error) = self.refresh() {
            self.status = format!("Refresh failed: {error:#}");
            return;
        }
        if let Some(key) = current_key {
            if let Some(position) = self.items.iter().position(|video| video.key == key) {
                self.current = position;
            }
        }
    }

    fn remove_marked_keys_for_mode(&mut self, music_mode: bool, keys: &[String]) {
        if self.music_mode == music_mode {
            for key in keys {
                self.marked.remove(key);
            }
            return;
        }
        let snapshot = if music_mode {
            self.saved_music_state.as_mut()
        } else {
            self.saved_video_state.as_mut()
        };
        if let Some(state) = snapshot {
            for key in keys {
                state.marked.remove(key);
            }
        }
    }

    fn toggle_music_mode(&mut self) {
        self.save_active_mode_state();
        self.music_mode = !self.music_mode;
        self.restore_active_mode_state();
        if self.music_mode {
            let _ = self.attach_existing_music();
        }
        self.needs_clear = true;
        self.status.clear();
    }

    fn filter_menu_entries(&self) -> Vec<String> {
        let sort = if self.filters.oldest_first {
            "Sort: Oldest → Newest"
        } else {
            "Sort: Newest → Oldest"
        };
        let mark = |enabled: bool| if enabled { " ✓" } else { "" };
        vec![
            sort.to_string(),
            format!("Only URL{}", mark(self.filters.only_url)),
            format!("Only local{}", mark(self.filters.only_local)),
            format!("Missing local{}", mark(self.filters.missing_local)),
        ]
    }

    fn filter_summary(&self) -> String {
        let mut parts = Vec::new();
        if self.filters.oldest_first {
            parts.push("oldest first");
        }
        if self.filters.only_url {
            parts.push("only URL");
        }
        if self.filters.only_local {
            parts.push("only local");
        }
        if self.filters.missing_local {
            parts.push("missing local");
        }
        if parts.is_empty() {
            "Filters: default (newest first)".to_string()
        } else {
            format!("Filters: {}", parts.join(", "))
        }
    }

    fn open_filter_menu(&mut self) {
        self.filter_menu_open = true;
        self.filter_menu_index = 0;
    }

    fn cancel_filter_menu(&mut self) {
        self.filter_menu_open = false;
        self.filter_menu_index = 0;
    }

    fn toggle_filter_option(&mut self, option: usize) {
        match option {
            0 => self.filters.oldest_first = !self.filters.oldest_first,
            1 => self.filters.only_url = !self.filters.only_url,
            2 => self.filters.only_local = !self.filters.only_local,
            3 => self.filters.missing_local = !self.filters.missing_local,
            _ => return,
        }
        self.needs_clear = true;
        match self.refresh() {
            Ok(()) => self.status = self.filter_summary(),
            Err(error) => self.status = format!("Refresh failed: {error:#}"),
        }
    }

    fn selected_music_entries(&self) -> (Vec<(String, String, String)>, usize) {
        let targets: Vec<Video> = if self.marked.is_empty() {
            self.items.get(self.current).cloned().into_iter().collect()
        } else {
            self.items
                .iter()
                .filter(|video| self.marked.contains(&video.key))
                .cloned()
                .collect()
        };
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
        (entries, missing)
    }

    fn start_music(&mut self) {
        let (entries, missing) = self.selected_music_entries();
        if entries.is_empty() {
            self.status = if missing == 0 {
                "Nothing to play as music".to_string()
            } else {
                "No local file or URL to play as music".to_string()
            };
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
                self.music_queue_scroll = None;
                if self.music_random {
                    if let Err(error) = self.shuffle_current_music(true) {
                        self.music_failed("random", error);
                        return;
                    }
                }
                self.marked.clear();
                self.status = if missing > 0 {
                    format!("Music: {missing} skipped (no local file or URL)")
                } else {
                    String::new()
                };
            }
            Some(Err(error)) => {
                self.drop_music();
                self.status = format!("Music failed: {error:#}");
            }
            None => {}
        }
    }

    fn music_add(&mut self) {
        let (entries, missing) = self.selected_music_entries();
        if entries.is_empty() {
            self.status = if missing == 0 {
                "Nothing to add to playlist".to_string()
            } else {
                "No local file or URL to add to playlist".to_string()
            };
            return;
        }
        let added = entries.len();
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
            .map(|session| session.ipc.append_playlist(&paths));
        match result {
            Some(Ok(())) => {
                if let Some(session) = self.music.as_mut() {
                    session.keys_by_path.extend(keys_by_path);
                    session.titles_by_path.extend(titles_by_path);
                    session.queue.extend(paths);
                }
                if self.music_random {
                    if let Err(error) = self.shuffle_current_music(true) {
                        self.music_failed("random", error);
                        return;
                    }
                }
                self.marked.clear();
                self.status = if missing > 0 {
                    format!("Music: added {added} ({missing} skipped)")
                } else {
                    format!("Music: added {added} to playlist")
                };
            }
            Some(Err(error)) => self.music_failed("add", error),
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

    fn shuffle_current_music(&mut self, shuffle: bool) -> Result<()> {
        let Some(session) = self.music.as_mut() else {
            return Ok(());
        };
        session.ipc.set_playlist_shuffled(shuffle)?;
        let playlist = session.ipc.fetch_playlist()?;
        if !playlist.is_empty() {
            session.queue = playlist;
        }
        self.music_queue_scroll = None;
        Ok(())
    }

    fn music_toggle_random(&mut self) {
        let enable = !self.music_random;
        if self.music.is_none() {
            self.music_random = enable;
            self.clear_status();
            return;
        }
        match self.shuffle_current_music(enable) {
            Ok(()) => {
                self.music_random = enable;
                self.clear_status();
            }
            Err(error) => self.music_failed("random", error),
        }
    }

    fn music_next(&mut self) {
        if !self.ensure_existing_music() {
            return;
        }
        let result = self.music.as_mut().map(|session| session.ipc.next());
        match result {
            Some(Ok(())) => self.clear_status(),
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
            Some(Ok(())) => self.clear_status(),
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
                self.clear_status();
            }
            Some(Ok(false)) => self.clear_status(),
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
            Some(Ok(())) => self.clear_status(),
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
            Some(Ok(())) => self.clear_status(),
            Some(Err(error)) => self.music_failed("seek", error),
            None => {}
        }
    }

    fn poll_music(&mut self) -> bool {
        let mut changed = false;
        let mut lost = false;
        let mut close_status = None;
        let mut path_changed = false;
        if let Some(session) = self.music.as_mut() {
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
        if path_changed {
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
        if self.music_mode {
            let mut keys = HashSet::new();
            if let Some(session) = &self.music {
                if session.ipc.is_playing() {
                    if let Some(key) = session.display_key() {
                        keys.insert(key.clone());
                    }
                }
            }
            return keys;
        }
        self.players
            .iter()
            .flat_map(|player| player.keys.iter().cloned())
            .collect()
    }

    fn playlist_keys(&self) -> HashSet<String> {
        if !self.music_mode {
            return HashSet::new();
        }
        let Some(session) = &self.music else {
            return HashSet::new();
        };
        session
            .queue
            .iter()
            .filter_map(|path| session.key_for_path(path).cloned())
            .collect()
    }
}

fn byte_index_for_char(text: &str, char_index: usize) -> usize {
    text.char_indices()
        .nth(char_index)
        .map(|(index, _)| index)
        .unwrap_or(text.len())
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

fn status_color(status: &str) -> Color {
    let lower = status.to_ascii_lowercase();
    let is_error = lower.contains("failed")
        || lower.contains("error")
        || lower.contains("invalid")
        || lower.contains("not found")
        || lower.contains("disconnected")
        || lower.contains("has no url")
        || lower.contains("no url for")
        || lower.contains("no local path")
        || lower.contains("nothing to play")
        || lower.starts_with("no ")
        || lower.starts_with("enter a valid")
        || lower.starts_with("enter at least")
        || lower.starts_with("clipboard url is not");
    if is_error { Color::Red } else { Color::Yellow }
}

fn download_destination(config: &Config, folder: Option<&str>) -> PathBuf {
    match folder.map(str::trim).filter(|folder| !folder.is_empty()) {
        Some(folder) => config.videos_root.join(folder.replace('\\', "/")),
        None => config.videos_root.clone(),
    }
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

fn video_has_url(video: &Video) -> bool {
    video
        .url
        .as_deref()
        .map(str::trim)
        .is_some_and(|url| !url.is_empty())
}

fn video_matches_filters(video: &Video, filters: VideoFilters) -> bool {
    let local = video.existing_local_path().is_some();
    let url = video_has_url(video);
    if filters.only_url && !url {
        return false;
    }
    if filters.only_local && !local {
        return false;
    }
    if filters.missing_local && (local || !url) {
        return false;
    }
    true
}

fn video_matches_filter(video: &Video, filter: &FolderFilter, videos_root: &Path) -> bool {
    let base = filter.folder.trim().trim_matches('/').to_lowercase();
    let direct_only = filter.terms.iter().any(|term| term == "*");
    let terms: Vec<String> = filter
        .terms
        .iter()
        .filter(|term| term.as_str() != "*")
        .map(|term| term.to_lowercase())
        .collect();
    if base.is_empty() && !direct_only && terms.is_empty() {
        return true;
    }
    let folders = video_folders(video, videos_root);
    let candidates: Vec<String> = if folders.is_empty() {
        if base.is_empty() {
            vec![String::new()]
        } else {
            Vec::new()
        }
    } else {
        folders
            .into_iter()
            .filter_map(|folder| {
                let folder = folder.trim_matches('/').to_lowercase();
                if base.is_empty() {
                    Some(folder)
                } else if folder == base {
                    Some(String::new())
                } else {
                    folder.strip_prefix(&format!("{base}/")).map(str::to_string)
                }
            })
            .collect()
    };
    candidates.into_iter().any(|relative| {
        if direct_only && !relative.is_empty() {
            return false;
        }
        relative.is_empty() || !terms.iter().any(|term| relative.contains(term))
    })
}

fn fuzzy_match(candidate: &str, query: &str) -> bool {
    let mut chars = candidate.chars().flat_map(char::to_lowercase);
    query
        .chars()
        .flat_map(char::to_lowercase)
        .all(|needle| chars.any(|character| character == needle))
}

fn fuzzy_match_positions(candidate: &str, query: &str) -> Option<(Vec<usize>, bool, usize, usize)> {
    let query_chars: Vec<char> = query.chars().flat_map(char::to_lowercase).collect();
    if query_chars.is_empty() {
        return Some((Vec::new(), true, 0, 0));
    }
    let candidate_lower: Vec<char> = candidate
        .chars()
        .map(|character| character.to_lowercase().next().unwrap_or(character))
        .collect();
    let mut matched = Vec::with_capacity(query_chars.len());
    let mut query_index = 0usize;
    for (index, character) in candidate_lower.iter().enumerate() {
        if *character == query_chars[query_index] {
            matched.push(index);
            query_index += 1;
            if query_index == query_chars.len() {
                break;
            }
        }
    }
    if query_index != query_chars.len() {
        return None;
    }
    let prefix = candidate_lower.starts_with(&query_chars);
    let start = matched.first().copied().unwrap_or(0);
    let span = matched
        .last()
        .copied()
        .unwrap_or(start)
        .saturating_sub(start)
        + 1;
    Some((matched, prefix, start, span))
}

fn push_styled_cells(spans: &mut Vec<Span<'static>>, cells: &[(char, Style)]) {
    let mut current_style: Option<Style> = None;
    let mut buffer = String::new();
    for (character, style) in cells {
        if current_style != Some(*style) {
            if let Some(style) = current_style {
                spans.push(Span::styled(std::mem::take(&mut buffer), style));
            }
            current_style = Some(*style);
        }
        buffer.push(*character);
    }
    if let Some(style) = current_style {
        spans.push(Span::styled(buffer, style));
    }
}

fn border_visual(
    current: bool,
    marked: bool,
    playing: bool,
    playlist: bool,
) -> (Color, BorderType, bool) {
    let border_type = if playing {
        if marked {
            BorderType::Double
        } else {
            BorderType::Rounded
        }
    } else if marked {
        BorderType::Double
    } else if current {
        BorderType::Thick
    } else {
        BorderType::Plain
    };
    let color = if current {
        Color::Yellow
    } else if playing {
        PLAYING_COLOR
    } else if marked {
        Color::Magenta
    } else if playlist {
        PLAYLIST_COLOR
    } else {
        Color::DarkGray
    };
    (color, border_type, current)
}

#[allow(deprecated)]
fn normalize_picker_font(picker: Picker) -> Picker {
    let reported = picker.font_size();
    let Ok(window) = ratatui::crossterm::terminal::window_size() else {
        return picker;
    };
    if window.columns == 0 || window.rows == 0 || window.width == 0 || window.height == 0 {
        return picker;
    }
    let width = ((window.width as u32 + window.columns as u32 / 2) / window.columns as u32)
        .clamp(1, u16::MAX as u32) as u16;
    let height = ((window.height as u32 + window.rows as u32 / 2) / window.rows as u32)
        .clamp(1, u16::MAX as u32) as u16;
    if reported.width == width && reported.height == height {
        return picker;
    }
    let protocol = picker.protocol_type();
    let mut fixed = Picker::from_fontsize(FontSize::new(width, height));
    fixed.set_protocol_type(protocol);
    fixed
}

fn music_cover_cells(max_cols: u16, max_rows: u16, font_w: u16, font_h: u16) -> (u16, u16) {
    if max_cols == 0 || max_rows == 0 {
        return (0, 0);
    }
    let fw = font_w.max(1) as u32;
    let fh = font_h.max(1) as u32;
    let max_cols = max_cols as u32;
    let max_rows = max_rows as u32;
    let full_rows = (max_cols * fw).div_ceil(fh).max(1);
    if full_rows <= max_rows {
        return (max_cols as u16, full_rows as u16);
    }
    let cols = ((max_rows * fh) / fw).max(1).min(max_cols);
    let rows = (cols * fw).div_ceil(fh).max(1).min(max_rows);
    (cols as u16, rows as u16)
}

fn fit_square_cells(max_w_px: u32, max_h_px: u32, font_w: u16, font_h: u16) -> (u16, u16) {
    let fw = font_w.max(1) as u32;
    let fh = font_h.max(1) as u32;
    let max_cols = (max_w_px / fw).max(1).min(u16::MAX as u32);
    let max_rows = (max_h_px / fh).max(1).min(u16::MAX as u32);
    let mut best: Option<(i64, u32, u32, u32, u32)> = None;
    for cols in 1..=max_cols {
        let width = cols * fw;
        let ideal_rows = ((width + fh / 2) / fh).clamp(1, max_rows);
        let start = ideal_rows.saturating_sub(1).max(1);
        let end = ideal_rows.saturating_add(1).min(max_rows);
        for rows in start..=end {
            let height = rows * fh;
            let short = width.min(height);
            let diff = width.abs_diff(height);
            let score = short as i64 * 4 - diff as i64 * 12;
            let candidate = (score, short, diff, cols, rows);
            if best.is_none_or(|current| {
                (candidate.0, candidate.1) > (current.0, current.1)
                    || ((candidate.0, candidate.1) == (current.0, current.1)
                        && candidate.2 < current.2)
            }) {
                best = Some(candidate);
            }
        }
    }
    let (_, _, _, cols, rows) = best.unwrap_or((0, 0, 0, 1, 1));
    (cols as u16, rows as u16)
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

fn decode_thumbnail(path: &Path) -> std::result::Result<DynamicImage, String> {
    let reader = image::ImageReader::open(path).map_err(|error| format!("open: {error}"))?;
    let reader = reader
        .with_guessed_format()
        .map_err(|error| format!("format: {error}"))?;
    reader.decode().map_err(|error| format!("decode: {error}"))
}

fn load_thumbnail(
    picker: &Picker,
    path: &Path,
) -> std::result::Result<(StatefulProtocol, f64), String> {
    let image = decode_thumbnail(path)?;
    let aspect = image.width() as f64 / image.height().max(1) as f64;
    Ok((picker.new_resize_protocol(image), aspect))
}

fn load_grid_thumbnail(
    picker: &Picker,
    path: &Path,
    width: u32,
    height: u32,
) -> std::result::Result<StatefulProtocol, String> {
    let image = decode_thumbnail(path)?;
    let cropped = image.resize_to_fill(
        width.max(1),
        height.max(1),
        image::imageops::FilterType::Triangle,
    );
    Ok(picker.new_resize_protocol(cropped))
}

fn first_line(text: &str) -> &str {
    text.lines().next().unwrap_or("").trim()
}

fn music_current_index(session: &MusicSession) -> usize {
    let playlist_pos = session.ipc.state().playlist_pos;
    if playlist_pos >= 0 && (playlist_pos as usize) < session.queue.len() {
        playlist_pos as usize
    } else {
        let current_key = session.display_key();
        session
            .queue
            .iter()
            .position(|path| session.key_for_path(path) == current_key)
            .unwrap_or(0)
    }
}

fn music_queue_start(
    queue_len: usize,
    current_index: usize,
    height: usize,
    scroll: Option<usize>,
) -> usize {
    if queue_len <= height || height == 0 {
        return 0;
    }
    let max_start = queue_len - height;
    match scroll {
        Some(start) => start.min(max_start),
        None => current_index
            .saturating_sub(height / 2)
            .min(max_start)
            .min(current_index),
    }
}

fn music_digit_index(start: usize, end: usize, digit: usize) -> Option<usize> {
    (start..end).find(|index| (index + 1) % 10 == digit)
}

fn music_state_icon(session: &MusicSession) -> &'static str {
    let state = session.ipc.state();
    if state.paused {
        ICON_PAUSE
    } else if state.path.is_some() {
        ICON_PLAY
    } else {
        ELLIPSIS
    }
}

fn shorten_for_display(text: &str, max_width: usize) -> String {
    if max_width == 0 {
        return String::new();
    }
    if UnicodeWidthStr::width(text) <= max_width {
        return text.to_string();
    }
    let budget = max_width.saturating_sub(1);
    let mut out = String::new();
    let mut used = 0usize;
    for ch in text.chars() {
        let width = UnicodeWidthChar::width(ch).unwrap_or(0);
        if used + width > budget {
            break;
        }
        out.push(ch);
        used += width;
    }
    out.push_str(ELLIPSIS);
    out
}

fn input_window(text: &str, cursor: usize, max_width: usize) -> (String, String) {
    let chars: Vec<char> = text.chars().collect();
    let cursor = cursor.min(chars.len());
    if max_width == 0 {
        return (String::new(), String::new());
    }
    let capacity = max_width.saturating_sub(1);
    let start = cursor
        .saturating_sub(capacity / 2)
        .min(chars.len().saturating_sub(capacity));
    let end = (start + capacity).min(chars.len());
    let cursor = cursor.min(end).max(start);
    let before: String = chars[start..cursor].iter().collect();
    let after: String = chars[cursor..end].iter().collect();
    (before, after)
}

fn single_line_title(text: &str, max_width: usize) -> String {
    let normalized = text.split_whitespace().collect::<Vec<_>>().join(" ");
    shorten_for_display(&normalized, max_width)
}

fn divider_line(width: usize, label: &str) -> Line<'static> {
    if width == 0 {
        return Line::default();
    }
    let line_style = Style::default().fg(Color::DarkGray);
    let padded = format!(" {label} ");
    let label = if UnicodeWidthStr::width(padded.as_str()) <= width {
        padded
    } else {
        shorten_for_display(label, width)
    };
    let label_width = UnicodeWidthStr::width(label.as_str());
    let remaining = width.saturating_sub(label_width);
    let left = remaining / 2;
    let right = remaining - left;
    let mut spans = Vec::with_capacity(3);
    if left > 0 {
        spans.push(Span::styled("─".repeat(left), line_style));
    }
    spans.push(Span::styled(label, Style::default().fg(Color::Gray)));
    if right > 0 {
        spans.push(Span::styled("─".repeat(right), line_style));
    }
    Line::from(spans)
}

fn manual_video_key() -> String {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or(0);
    format!("manual:{nanos}")
}

fn expand_tilde(raw: &str) -> String {
    if raw == "~" {
        return dirs::home_dir()
            .map(|home| home.to_string_lossy().into_owned())
            .unwrap_or_else(|| raw.to_string());
    }
    if let Some(rest) = raw.strip_prefix("~/") {
        if let Some(home) = dirs::home_dir() {
            return home.join(rest).to_string_lossy().into_owned();
        }
    }
    raw.to_string()
}

fn format_file_size(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KB", "MB", "GB", "TB"];
    if bytes < 1024 {
        return format!("{bytes} B");
    }
    let mut value = bytes as f64;
    let mut unit = 0usize;
    while value >= 1024.0 && unit + 1 < UNITS.len() {
        value /= 1024.0;
        unit += 1;
    }
    if value >= 10.0 {
        format!("{value:.0} {}", UNITS[unit])
    } else {
        format!("{value:.1} {}", UNITS[unit])
    }
}

fn format_relative_time(timestamp: i64, now: i64) -> String {
    let seconds = now.saturating_sub(timestamp);
    if seconds < 0 {
        return "just now".to_string();
    }
    if seconds < 60 {
        return "just now".to_string();
    }
    if seconds < 3600 {
        let minutes = seconds / 60;
        return if minutes == 1 {
            "1 minute ago".to_string()
        } else {
            format!("{minutes} minutes ago")
        };
    }
    let hours = seconds / 3600;
    if hours < 24 {
        return if hours == 1 {
            "1 hour ago".to_string()
        } else {
            format!("{hours} hours ago")
        };
    }
    let days = hours / 24;
    if days < 30 {
        return if days == 1 {
            "1 day ago".to_string()
        } else {
            format!("{days} days ago")
        };
    }
    let months = days / 30;
    if months < 12 {
        return if months == 1 {
            "1 month ago".to_string()
        } else {
            format!("{months} months ago")
        };
    }
    let years = days / 365;
    if years == 1 {
        "1 year ago".to_string()
    } else {
        format!("{years} years ago")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn video_in_folder(folder: Option<&str>) -> Video {
        Video {
            key: "test".to_string(),
            url: None,
            fingerprint: None,
            title: None,
            ext: None,
            format_id: None,
            thumb_path: None,
            thumb_checksum: None,
            source: "test".to_string(),
            frame_timestamp: None,
            duration: None,
            width: None,
            height: None,
            codec: None,
            size: None,
            updated_at: 0,
            folder: folder.map(str::to_string),
            locations: Vec::new(),
        }
    }

    #[test]
    fn formats_file_sizes_and_relative_times() {
        assert_eq!(format_file_size(512), "512 B");
        assert_eq!(format_file_size(1536), "1.5 KB");
        assert_eq!(format_file_size(15 * 1024 * 1024), "15 MB");
        assert_eq!(format_relative_time(100, 130), "just now");
        assert_eq!(format_relative_time(0, 120), "2 minutes ago");
        assert_eq!(format_relative_time(0, 7200), "2 hours ago");
        assert_eq!(format_relative_time(0, 2 * 86400), "2 days ago");
    }

    #[test]
    fn shorten_for_display_uses_single_cell_ellipsis() {
        assert_eq!(shorten_for_display("abcdef", 0), "");
        assert_eq!(shorten_for_display("abcdef", 1), "…");
        assert_eq!(shorten_for_display("abcdef", 4), "abc…");
        assert_eq!(
            UnicodeWidthStr::width(shorten_for_display("abcdef", 4).as_str()),
            4
        );
    }

    #[test]
    fn music_visible_digit_matches_track_number_units() {
        assert_eq!(music_digit_index(18, 27, 6), Some(25));
        assert_eq!(music_digit_index(18, 27, 1), Some(20));
        assert_eq!(music_digit_index(18, 27, 9), Some(18));
        assert_eq!(music_digit_index(18, 27, 0), Some(19));
        assert_eq!(music_digit_index(18, 27, 8), None);
    }

    #[test]
    fn folder_filter_parses_exclusions() {
        assert_eq!(
            FolderFilter::parse("  music  !live !* ").to_filter_string(),
            "music !live !*"
        );
        assert_eq!(
            FolderFilter::parse("!live"),
            FolderFilter {
                folder: String::new(),
                terms: vec!["live".to_string()],
            }
        );
    }

    #[test]
    fn folder_filter_matches_folders_and_exclusions() {
        let root = Path::new("/videos");
        let filter = FolderFilter::parse("music !live !*");
        assert!(video_matches_filter(
            &video_in_folder(Some("music")),
            &filter,
            root
        ));
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/live")),
            &filter,
            root
        ));
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/live/sub")),
            &filter,
            root
        ));
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/concert")),
            &filter,
            root
        ));

        let exclude_only = FolderFilter::parse("!live");
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/concert/live")),
            &exclude_only,
            root
        ));
        assert!(video_matches_filter(
            &video_in_folder(Some("music/concert")),
            &exclude_only,
            root
        ));

        let exclude_only = FolderFilter::parse("!clip");
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/clips/live")),
            &exclude_only,
            root
        ));
        assert!(video_matches_filter(
            &video_in_folder(Some("music/live")),
            &exclude_only,
            root
        ));

        let direct_only = FolderFilter::parse("music !*");
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/live/sub")),
            &direct_only,
            root
        ));
        assert!(video_matches_filter(
            &video_in_folder(Some("music")),
            &direct_only,
            root
        ));

        let default_filter = FolderFilter::parse(VIDEO_DEFAULT_FILTER);
        assert!(!video_matches_filter(
            &video_in_folder(Some("music/song")),
            &default_filter,
            root
        ));
        assert!(!video_matches_filter(
            &video_in_folder(Some("xxx/clip")),
            &default_filter,
            root
        ));
        assert!(video_matches_filter(
            &video_in_folder(Some("documentaries/clip")),
            &default_filter,
            root
        ));
    }

    #[test]
    fn video_filters_toggle_and_combine() {
        let mut online = video_in_folder(None);
        online.url = Some("https://example.com/video".to_string());
        let local_only = VideoFilters {
            only_local: true,
            ..Default::default()
        };
        assert!(!video_matches_filters(&online, local_only));

        let only_url = VideoFilters {
            only_url: true,
            ..Default::default()
        };
        assert!(video_matches_filters(&online, only_url));

        let missing_local = VideoFilters {
            missing_local: true,
            ..Default::default()
        };
        assert!(video_matches_filters(&online, missing_local));

        let local_offline = video_in_folder(None);
        assert!(!video_matches_filters(&local_offline, missing_local));
        assert!(video_matches_filters(
            &local_offline,
            VideoFilters::default()
        ));
    }
}
