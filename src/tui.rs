use crate::config::Config;
use crate::import;
use crate::library::{Library, Video};
use crate::media;
use crate::mpv::{self, MpvIpc};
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
use std::path::Path;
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
    status: String,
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
            status: String::new(),
            needs_clear: false,
            should_quit: false,
        };
        app.refresh()?;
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
            self.failed_thumbs.insert(key.to_string());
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
        let metrics = self.metrics(area);
        let content = metrics.grid;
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
        let bottom_height = BOTTOM_HEIGHT.min(area.height);
        let top = area.y + area.height - bottom_height;
        let row = |index: u16| -> Option<Rect> {
            if index < bottom_height {
                Some(Rect::new(area.x, top + index, area.width, 1))
            } else {
                None
            }
        };

        if let Some(rect) = row(0) {
            let status = if self.scan_rx.is_some() {
                if self.status == "Scan already running" {
                    self.status.clone()
                } else {
                    format!("Scanning {}...", self.config.videos_root.display())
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
        if let Some(rect) = row(1) {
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
            Line::from("Folders       / fuzzy-find folders in videos root"),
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
                    // Reserved for opening the record URL in a browser.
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
        for video in &targets {
            match video.existing_local_path() {
                Some(path) => entries.push((video.key.clone(), path.to_string())),
                None => missing += 1,
            }
        }
        if entries.is_empty() {
            self.status = "No local video file to play".to_string();
            return;
        }
        let paths: Vec<String> = entries.iter().map(|(_, path)| path.clone()).collect();

        let spawn = |arguments: &[String]| -> std::io::Result<Child> {
            let mut command = Command::new("mpv");
            command.arg("--no-terminal").arg("--");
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
                .push_str(&format!(" ({missing} skipped: no local file)"));
        }
    }

    fn ensure_music_for_launch(&mut self) -> Result<()> {
        if self.music.is_some() {
            return Ok(());
        }
        let socket = mpv::socket_path();
        if let Ok(ipc) = MpvIpc::connect(&socket) {
            self.music = Some(MusicSession {
                ipc,
                child: None,
                keys_by_path: HashMap::new(),
                titles_by_path: HashMap::new(),
                queue: Vec::new(),
            });
            return Ok(());
        }
        let mut child = mpv::spawn_idle(&socket)?;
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
        let socket = mpv::socket_path();
        match MpvIpc::connect(&socket) {
            Ok(ipc) => {
                self.music = Some(MusicSession {
                    ipc,
                    child: None,
                    keys_by_path: HashMap::new(),
                    titles_by_path: HashMap::new(),
                    queue: Vec::new(),
                });
                true
            }
            Err(_) => {
                self.status = "Music: no active session (press Enter to play)".to_string();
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
        if !self.music_mode {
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
            match video.existing_local_path() {
                Some(path) => {
                    let path = normalize_local_path(path);
                    entries.push((video.key.clone(), path, video.display_title()));
                }
                None => missing += 1,
            }
        }
        if entries.is_empty() {
            self.status = "No local video file to play".to_string();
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
                    format!("Music: {missing} skipped (no local file)")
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

fn video_folders(video: &Video, videos_root: &Path) -> Vec<String> {
    let mut folders: Vec<String> = Vec::new();
    if let Some(folder) = video.folder.as_deref() {
        let folder = folder.trim();
        if !folder.is_empty() {
            folders.push(folder.replace('\\', "/"));
        }
    }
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
