use anyhow::{Context, Result, bail};
use serde_json::{Value, json};
use std::env;
use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct MpvState {
    pub paused: bool,
    pub idle_active: bool,
    pub path: Option<String>,
    pub playlist_pos: i64,
    pub playlist_count: i64,
    pub time_pos: Option<f64>,
    pub duration: Option<f64>,
    pub volume: Option<f64>,
}

impl Default for MpvState {
    fn default() -> Self {
        Self {
            paused: false,
            idle_active: false,
            path: None,
            playlist_pos: -1,
            playlist_count: 0,
            time_pos: None,
            duration: None,
            volume: None,
        }
    }
}

impl MpvState {
    pub fn is_playing(&self) -> bool {
        !self.paused && !self.idle_active && self.path.is_some()
    }
}

pub struct MpvIpc {
    stream: UnixStream,
    buffer: Vec<u8>,
    state: MpvState,
    pending_playlist: Option<Vec<String>>,
}

impl MpvIpc {
    pub fn connect(socket: &Path) -> Result<Self> {
        let stream = UnixStream::connect(socket)
            .with_context(|| format!("connect to mpv IPC at {}", socket.display()))?;
        stream.set_nonblocking(true)?;
        let mut ipc = Self {
            stream,
            buffer: Vec::new(),
            state: MpvState::default(),
            pending_playlist: None,
        };
        ipc.start_observing()?;
        Ok(ipc)
    }

    fn start_observing(&mut self) -> Result<()> {
        for (id, name) in [
            (1, "pause"),
            (2, "idle-active"),
            (3, "path"),
            (4, "playlist-pos"),
            (5, "playlist-count"),
            (6, "time-pos"),
            (7, "duration"),
            (8, "volume"),
        ] {
            self.send_command(json!(["observe_property", id, name]))?;
        }
        for (request_id, name) in [
            (101, "pause"),
            (102, "idle-active"),
            (103, "path"),
            (104, "playlist-pos"),
            (105, "playlist-count"),
            (106, "time-pos"),
            (107, "duration"),
            (108, "volume"),
        ] {
            self.send_request(request_id, json!(["get_property", name]))?;
        }
        Ok(())
    }

    fn send_command(&mut self, command: Value) -> Result<()> {
        self.send_payload(json!({ "command": command }))
    }

    fn send_request(&mut self, request_id: i64, command: Value) -> Result<()> {
        self.send_payload(json!({ "command": command, "request_id": request_id }))
    }

    fn send_payload(&mut self, payload: Value) -> Result<()> {
        let mut bytes = serde_json::to_vec(&payload)?;
        bytes.push(b'\n');
        let deadline = Instant::now() + Duration::from_millis(250);
        let mut written = 0usize;
        while written < bytes.len() {
            match self.stream.write(&bytes[written..]) {
                Ok(0) => bail!("mpv IPC connection closed"),
                Ok(count) => written += count,
                Err(error)
                    if matches!(error.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) =>
                {
                    if Instant::now() >= deadline {
                        bail!("mpv IPC write timed out");
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
                Err(error) => return Err(error).context("write mpv IPC command"),
            }
        }
        Ok(())
    }

    pub fn poll(&mut self) -> Result<bool> {
        let mut changed = false;
        let mut chunk = [0u8; 4096];
        loop {
            match self.stream.read(&mut chunk) {
                Ok(0) => bail!("mpv IPC closed"),
                Ok(count) => self.buffer.extend_from_slice(&chunk[..count]),
                Err(error) if error.kind() == ErrorKind::WouldBlock => break,
                Err(error) if error.kind() == ErrorKind::Interrupted => continue,
                Err(error) => return Err(error).context("read mpv IPC"),
            }
        }

        let mut consumed = 0usize;
        while let Some(relative) = self.buffer[consumed..]
            .iter()
            .position(|byte| *byte == b'\n')
        {
            let end = consumed + relative;
            let line = String::from_utf8_lossy(&self.buffer[consumed..end]).into_owned();
            consumed = end + 1;
            if line.trim().is_empty() {
                continue;
            }
            let Ok(value) = serde_json::from_str::<Value>(&line) else {
                continue;
            };
            if self.handle_message(&value)? {
                changed = true;
            }
        }
        if consumed > 0 {
            self.buffer.drain(..consumed);
        }
        if self.buffer.len() > 1 << 20 {
            self.buffer.clear();
        }
        Ok(changed)
    }

    fn handle_message(&mut self, value: &Value) -> Result<bool> {
        let event = value.get("event").and_then(Value::as_str);
        if event == Some("shutdown") {
            bail!("mpv IPC closed");
        }
        if event == Some("property-change") {
            let name = value.get("name").and_then(Value::as_str);
            let data = value.get("data");
            return Ok(self.apply_property(name, data));
        }
        if let Some(request_id) = value.get("request_id").and_then(Value::as_i64) {
            let success = value.get("error").and_then(Value::as_str) == Some("success");
            if request_id == 200 {
                if !success {
                    let message = value
                        .get("error")
                        .and_then(Value::as_str)
                        .unwrap_or("unknown error");
                    bail!("mpv playlist query failed: {message}");
                }
                let playlist = value
                    .get("data")
                    .and_then(Value::as_array)
                    .map(|entries| {
                        entries
                            .iter()
                            .filter_map(|entry| {
                                entry
                                    .get("filename")
                                    .and_then(Value::as_str)
                                    .or_else(|| entry.as_str())
                                    .map(str::to_string)
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                self.pending_playlist = Some(playlist);
                return Ok(true);
            }
            if success {
                let name = match request_id {
                    101 => Some("pause"),
                    102 => Some("idle-active"),
                    103 => Some("path"),
                    104 => Some("playlist-pos"),
                    105 => Some("playlist-count"),
                    106 => Some("time-pos"),
                    107 => Some("duration"),
                    108 => Some("volume"),
                    _ => None,
                };
                let data = value.get("data");
                return Ok(self.apply_property(name, data));
            }
        }
        Ok(false)
    }

    pub fn fetch_playlist(&mut self) -> Result<Vec<String>> {
        self.pending_playlist = None;
        self.send_request(200, json!(["get_property", "playlist"]))?;
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            self.poll()?;
            if let Some(playlist) = self.pending_playlist.take() {
                return Ok(playlist);
            }
            if Instant::now() >= deadline {
                bail!("timed out querying mpv playlist");
            }
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    fn apply_property(&mut self, name: Option<&str>, data: Option<&Value>) -> bool {
        match name {
            Some("pause") => {
                let Some(paused) = data.and_then(Value::as_bool) else {
                    return false;
                };
                if self.state.paused == paused {
                    false
                } else {
                    self.state.paused = paused;
                    true
                }
            }
            Some("idle-active") => {
                let Some(idle) = data.and_then(Value::as_bool) else {
                    return false;
                };
                if self.state.idle_active == idle {
                    false
                } else {
                    self.state.idle_active = idle;
                    true
                }
            }
            Some("path") => {
                let path = match data {
                    Some(Value::String(path)) => Some(path.clone()),
                    Some(Value::Null) | None => None,
                    Some(_) => return false,
                };
                if self.state.path == path {
                    false
                } else {
                    self.state.path = path;
                    true
                }
            }
            Some("playlist-pos") => {
                let pos = data.and_then(Value::as_i64).unwrap_or(-1);
                if self.state.playlist_pos == pos {
                    false
                } else {
                    self.state.playlist_pos = pos;
                    true
                }
            }
            Some("playlist-count") => {
                let Some(count) = data.and_then(Value::as_i64) else {
                    return false;
                };
                if self.state.playlist_count == count {
                    false
                } else {
                    self.state.playlist_count = count;
                    true
                }
            }
            Some("time-pos") => {
                let value = data.and_then(Value::as_f64);
                if self.state.time_pos == value {
                    false
                } else {
                    self.state.time_pos = value;
                    true
                }
            }
            Some("duration") => {
                let value = data.and_then(Value::as_f64);
                if self.state.duration == value {
                    false
                } else {
                    self.state.duration = value;
                    true
                }
            }
            Some("volume") => {
                let value = data.and_then(Value::as_f64);
                if self.state.volume == value {
                    false
                } else {
                    self.state.volume = value;
                    true
                }
            }
            _ => false,
        }
    }

    pub fn state(&self) -> &MpvState {
        &self.state
    }

    pub fn is_playing(&self) -> bool {
        self.state.is_playing()
    }

    pub fn load_playlist(&mut self, paths: &[String]) -> Result<()> {
        if paths.is_empty() {
            return Ok(());
        }
        self.send_command(json!(["set_property", "vid", "no"]))?;
        self.send_command(json!(["playlist-clear"]))?;
        for (index, path) in paths.iter().enumerate() {
            let mode = if index == 0 { "replace" } else { "append" };
            self.send_command(json!(["loadfile", path, mode]))?;
        }
        self.send_command(json!(["set_property", "pause", false]))
    }

    pub fn append_playlist(&mut self, paths: &[String]) -> Result<()> {
        if paths.is_empty() {
            return Ok(());
        }
        self.send_command(json!(["set_property", "vid", "no"]))?;
        for (index, path) in paths.iter().enumerate() {
            let mode = if index == 0 { "append-play" } else { "append" };
            self.send_command(json!(["loadfile", path, mode]))?;
        }
        Ok(())
    }

    pub fn toggle_pause(&mut self) -> Result<()> {
        self.send_command(json!(["cycle", "pause"]))
    }

    pub fn next(&mut self) -> Result<()> {
        self.send_command(json!(["playlist-next"]))
    }

    pub fn previous(&mut self) -> Result<()> {
        self.send_command(json!(["playlist-prev"]))
    }

    pub fn set_playlist_shuffled(&mut self, shuffle: bool) -> Result<()> {
        let command = if shuffle {
            "playlist-shuffle"
        } else {
            "playlist-unshuffle"
        };
        self.send_command(json!([command]))
    }

    pub fn play_playlist_index(&mut self, index: usize) -> Result<()> {
        self.send_command(json!(["set_property", "playlist-pos", index as i64]))
    }

    pub fn move_track(&mut self, delta: i64) -> Result<bool> {
        let old = self.state.playlist_pos;
        let target = old + delta;
        if old < 0 || target < 0 || target >= self.state.playlist_count {
            return Ok(false);
        }
        let insert_at = if delta > 0 { target + 1 } else { target };
        self.send_command(json!(["playlist-move", old, insert_at]))?;
        Ok(true)
    }

    pub fn add_volume(&mut self, delta: i64) -> Result<()> {
        self.send_command(json!(["add", "volume", delta]))
    }

    pub fn seek_relative(&mut self, seconds: f64) -> Result<()> {
        self.send_command(json!(["seek", seconds, "relative"]))
    }

    pub fn set_ytdl_format(&mut self, format: &str) -> Result<()> {
        self.send_command(json!(["set_property", "ytdl-format", format]))
    }

    pub fn quit(&mut self) -> Result<()> {
        self.send_command(json!(["quit"]))
    }
}

pub fn socket_path() -> PathBuf {
    if let Some(value) = env::var_os("GALLERY_MPV_SOCKET").filter(|value| !value.is_empty()) {
        return PathBuf::from(value);
    }
    let dir = env::var_os("XDG_RUNTIME_DIR")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(env::temp_dir);
    let user = env::var("USER")
        .ok()
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| "user".to_string());
    let safe_user: String = user
        .chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() || matches!(character, '-' | '_') {
                character
            } else {
                '_'
            }
        })
        .collect();
    dir.join(format!("gallery-mpv-{safe_user}.sock"))
}

pub fn spawn_idle(socket: &Path, ytdl_format: Option<&str>) -> Result<Child> {
    if let Some(parent) = socket.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("create mpv socket directory {}", parent.display()))?;
    }
    let _ = fs::remove_file(socket);
    let mut command = Command::new("mpv");
    command
        .arg("--no-terminal")
        .arg("--no-video")
        .arg("--force-window=no")
        .arg("--idle=yes")
        .arg("--really-quiet")
        .arg(format!("--input-ipc-server={}", socket.display()));
    if let Some(format) = ytdl_format {
        command
            .arg("--ytdl=yes")
            .arg(format!("--ytdl-format={format}"));
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .context("start mpv audio player")
}
