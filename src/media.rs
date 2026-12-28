use anyhow::{Context, Result, anyhow, bail};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

const FINGERPRINT_VERSION: &str = "gallery-fp-v1";
const HASH_CHUNK: u64 = 1024 * 1024;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Default)]
pub struct ProbeInfo {
    pub duration: Option<f64>,
    pub width: Option<u32>,
    pub height: Option<u32>,
    pub codec: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FingerprintMode {
    HeadTail,
    Full,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ThumbFormat {
    Jpeg,
    Webp,
}

impl ThumbFormat {
    pub fn ext(self) -> &'static str {
        match self {
            Self::Jpeg => "jpg",
            Self::Webp => "webp",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Thumbnail {
    pub filename: String,
    pub checksum: String,
}

pub fn probe(path: &Path) -> Result<ProbeInfo> {
    let output = Command::new("ffprobe")
        .args([
            "-v",
            "error",
            "-print_format",
            "json",
            "-show_format",
            "-show_streams",
        ])
        .arg(path)
        .output()
        .context("failed to run ffprobe (is ffmpeg installed?)")?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        bail!("ffprobe failed for {}: {}", path.display(), stderr.trim());
    }
    let json: Value = serde_json::from_slice(&output.stdout)
        .with_context(|| format!("invalid ffprobe output for {}", path.display()))?;
    parse_probe(&json, path)
}

fn parse_probe(json: &Value, path: &Path) -> Result<ProbeInfo> {
    let streams = json
        .get("streams")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let stream = streams
        .iter()
        .find(|stream| {
            stream.get("codec_type").and_then(Value::as_str) == Some("video")
                && stream
                    .get("disposition")
                    .and_then(|disposition| disposition.get("attached_pic"))
                    .and_then(Value::as_i64)
                    .unwrap_or(0)
                    == 0
        })
        .or_else(|| {
            streams
                .iter()
                .find(|stream| stream.get("codec_type").and_then(Value::as_str) == Some("audio"))
        })
        .ok_or_else(|| anyhow!("no video or audio stream found in {}", path.display()))?;

    let format = json.get("format");
    let duration = json_number(stream.get("duration"))
        .or_else(|| json_number(format.and_then(|format| format.get("duration"))))
        .filter(|duration| duration.is_finite() && *duration > 0.0);
    let width = stream
        .get("width")
        .and_then(Value::as_u64)
        .and_then(|value| u32::try_from(value).ok())
        .filter(|value| *value > 0);
    let height = stream
        .get("height")
        .and_then(Value::as_u64)
        .and_then(|value| u32::try_from(value).ok())
        .filter(|value| *value > 0);
    let codec = stream
        .get("codec_name")
        .and_then(Value::as_str)
        .filter(|codec| !codec.is_empty())
        .map(str::to_string);

    Ok(ProbeInfo {
        duration,
        width,
        height,
        codec,
    })
}

fn json_number(value: Option<&Value>) -> Option<f64> {
    match value? {
        Value::Number(number) => number.as_f64(),
        Value::String(text) => text.trim().parse().ok(),
        _ => None,
    }
}

pub fn fingerprint(
    path: &Path,
    info: &ProbeInfo,
    size: u64,
    mode: FingerprintMode,
) -> Result<String> {
    let mut file = File::open(path).with_context(|| format!("open {}", path.display()))?;
    let mut hasher = Sha256::new();

    hasher.update(FINGERPRINT_VERSION.as_bytes());
    hasher.update([0]);
    match mode {
        FingerprintMode::HeadTail => hasher.update(b"headtail"),
        FingerprintMode::Full => hasher.update(b"full"),
    }
    hasher.update([0]);
    hasher.update(size.to_le_bytes());
    hasher.update([0]);
    let duration_ms = info
        .duration
        .filter(|duration| duration.is_finite() && *duration >= 0.0)
        .map(|duration| (duration * 1000.0).round() as i64);
    hasher.update(
        duration_ms
            .map(|v| v.to_string())
            .unwrap_or_default()
            .as_bytes(),
    );
    hasher.update([0]);
    hasher.update(
        info.width
            .map(|v| v.to_string())
            .unwrap_or_default()
            .as_bytes(),
    );
    hasher.update([0]);
    hasher.update(
        info.height
            .map(|v| v.to_string())
            .unwrap_or_default()
            .as_bytes(),
    );
    hasher.update([0]);
    hasher.update(info.codec.as_deref().unwrap_or("").as_bytes());
    hasher.update([0]);

    match mode {
        FingerprintMode::HeadTail => {
            let first_len = size.min(HASH_CHUNK) as usize;
            let mut first = vec![0u8; first_len];
            file.read_exact(&mut first)
                .with_context(|| format!("read head of {}", path.display()))?;
            hasher.update(sha256_hex(&first).as_bytes());
            hasher.update([0]);
            if size > HASH_CHUNK {
                let mut last = vec![0u8; HASH_CHUNK as usize];
                file.seek(SeekFrom::Start(size - HASH_CHUNK))?;
                file.read_exact(&mut last)
                    .with_context(|| format!("read tail of {}", path.display()))?;
                hasher.update(sha256_hex(&last).as_bytes());
            }
        }
        FingerprintMode::Full => {
            file.seek(SeekFrom::Start(0))?;
            let mut buffer = [0u8; 64 * 1024];
            loop {
                let read = file.read(&mut buffer)?;
                if read == 0 {
                    break;
                }
                hasher.update(&buffer[..read]);
            }
        }
    }

    Ok(hex(&hasher.finalize()))
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex(&hasher.finalize())
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

pub fn default_timestamp(duration: Option<f64>) -> f64 {
    match duration {
        Some(duration) if duration.is_finite() && duration > 0.0 => {
            clamp_timestamp(duration * 0.1, Some(duration))
        }
        _ => 0.0,
    }
}

pub fn clamp_timestamp(timestamp: f64, duration: Option<f64>) -> f64 {
    let timestamp = if timestamp.is_finite() && timestamp >= 0.0 {
        timestamp
    } else {
        0.0
    };
    match duration {
        Some(duration) if duration.is_finite() && duration > 0.0 => timestamp.min(duration),
        _ => timestamp,
    }
}

pub fn parse_timestamp(input: &str, duration: Option<f64>) -> Result<f64> {
    let input = input.trim();
    if input.is_empty() {
        bail!("empty timestamp");
    }

    let raw = if let Some(percent) = input.strip_suffix('%') {
        let percent: f64 = percent
            .trim()
            .parse()
            .with_context(|| format!("invalid percentage timestamp: {input}"))?;
        if !percent.is_finite() || percent < 0.0 {
            bail!("invalid percentage timestamp: {input}");
        }
        let duration =
            duration.ok_or_else(|| anyhow!("percentage timestamp requires a known duration"))?;
        duration * percent / 100.0
    } else if input.contains(':') {
        let parts: Vec<&str> = input.split(':').collect();
        if parts.len() > 3 {
            bail!("invalid timestamp: {input}");
        }
        let mut seconds = 0.0;
        for part in parts {
            let value: f64 = part
                .trim()
                .parse()
                .with_context(|| format!("invalid timestamp: {input}"))?;
            if !value.is_finite() || value < 0.0 {
                bail!("invalid timestamp: {input}");
            }
            seconds = seconds * 60.0 + value;
        }
        seconds
    } else {
        let seconds: f64 = input
            .parse()
            .with_context(|| format!("invalid timestamp: {input}"))?;
        if !seconds.is_finite() || seconds < 0.0 {
            bail!("invalid timestamp: {input}");
        }
        seconds
    };

    Ok(clamp_timestamp(raw, duration))
}

pub fn format_duration(seconds: f64) -> String {
    if !seconds.is_finite() || seconds < 0.0 {
        return "-".to_string();
    }
    let total = seconds.round() as u64;
    let hours = total / 3600;
    let minutes = (total % 3600) / 60;
    let seconds = total % 60;
    if hours > 0 {
        format!("{hours:02}:{minutes:02}:{seconds:02}")
    } else {
        format!("{minutes:02}:{seconds:02}")
    }
}

pub fn sanitize_key(key: &str) -> String {
    let mut out = String::with_capacity(key.len());
    for ch in key.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}

pub fn generate_thumbnail(
    video: &Path,
    thumbs_dir: &Path,
    key: &str,
    duration: Option<f64>,
    timestamp: f64,
    width: u32,
    format: ThumbFormat,
) -> Result<(Thumbnail, f64)> {
    fs::create_dir_all(thumbs_dir)
        .with_context(|| format!("create thumbnail directory {}", thumbs_dir.display()))?;

    let clamped = clamp_timestamp(timestamp, duration);
    let base = sanitize_key(key);
    let filename = format!("{base}.{}", format.ext());
    let final_path = thumbs_dir.join(&filename);

    let extract = |ts: f64| -> Result<()> {
        let tmp_name = format!(
            ".{base}.{}.{}.tmp.{}",
            std::process::id(),
            TMP_COUNTER.fetch_add(1, Ordering::Relaxed),
            format.ext()
        );
        let tmp_path = thumbs_dir.join(&tmp_name);
        let _ = fs::remove_file(&tmp_path);

        let mut command = Command::new("ffmpeg");
        command.args(["-hide_banner", "-loglevel", "error", "-y"]);
        if ts > 0.0 {
            command.arg("-ss").arg(format!("{ts:.3}"));
        }
        command
            .arg("-i")
            .arg(video)
            .args(["-frames:v", "1"])
            .arg("-vf")
            .arg(format!("scale={}:-2", width.max(2)));
        match format {
            ThumbFormat::Jpeg => {
                command.args(["-q:v", "3"]);
            }
            ThumbFormat::Webp => {
                command.args(["-c:v", "libwebp", "-quality", "80"]);
            }
        }
        command.arg(&tmp_path);

        let output = command
            .output()
            .context("failed to run ffmpeg (is ffmpeg installed?)")?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            let _ = fs::remove_file(&tmp_path);
            bail!(
                "ffmpeg thumbnail extraction failed for {}: {}",
                video.display(),
                stderr.trim()
            );
        }
        let produced = fs::metadata(&tmp_path)
            .map(|meta| meta.len() > 0)
            .unwrap_or(false);
        if !produced {
            let _ = fs::remove_file(&tmp_path);
            bail!("ffmpeg produced no thumbnail for {}", video.display());
        }
        fs::rename(&tmp_path, &final_path)
            .with_context(|| format!("move thumbnail to {}", final_path.display()))?;
        Ok(())
    };

    let mut effective = clamped;
    if let Err(first_error) = extract(clamped) {
        if clamped > 0.0 {
            extract(0.0).with_context(|| {
                format!("also failed at timestamp {clamped:.3}s (original error: {first_error})")
            })?;
            effective = 0.0;
        } else {
            return Err(first_error);
        }
    }

    let bytes = fs::read(&final_path)
        .with_context(|| format!("read thumbnail {}", final_path.display()))?;
    Ok((
        Thumbnail {
            filename,
            checksum: sha256_hex(&bytes),
        },
        effective,
    ))
}

pub fn normalize_thumbnail_image(
    source: &Path,
    thumbs_dir: &Path,
    key: &str,
    width: u32,
    format: ThumbFormat,
) -> Result<Thumbnail> {
    fs::create_dir_all(thumbs_dir)
        .with_context(|| format!("create thumbnail directory {}", thumbs_dir.display()))?;
    let base = sanitize_key(key);
    let filename = format!("{base}.{}", format.ext());
    let final_path = thumbs_dir.join(&filename);
    let tmp_name = format!(
        ".{base}.{}.{}.tmp.{}",
        std::process::id(),
        TMP_COUNTER.fetch_add(1, Ordering::Relaxed),
        format.ext()
    );
    let tmp_path = thumbs_dir.join(&tmp_name);
    let _ = fs::remove_file(&tmp_path);

    let mut command = Command::new("ffmpeg");
    command
        .args(["-hide_banner", "-loglevel", "error", "-y", "-i"])
        .arg(source)
        .args(["-frames:v", "1", "-vf"])
        .arg(format!("scale={}:-2", width.max(2)));
    match format {
        ThumbFormat::Jpeg => {
            command.args(["-q:v", "3"]);
        }
        ThumbFormat::Webp => {
            command.args(["-c:v", "libwebp", "-quality", "80"]);
        }
    }
    command.arg(&tmp_path);

    let output = command
        .output()
        .context("failed to run ffmpeg (is ffmpeg installed?)")?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let _ = fs::remove_file(&tmp_path);
        bail!(
            "ffmpeg thumbnail normalization failed for {}: {}",
            source.display(),
            stderr.trim()
        );
    }
    let produced = fs::metadata(&tmp_path)
        .map(|meta| meta.len() > 0)
        .unwrap_or(false);
    if !produced {
        let _ = fs::remove_file(&tmp_path);
        bail!(
            "ffmpeg produced no normalized thumbnail for {}",
            source.display()
        );
    }
    fs::rename(&tmp_path, &final_path)
        .with_context(|| format!("move thumbnail to {}", final_path.display()))?;
    let bytes = fs::read(&final_path)
        .with_context(|| format!("read thumbnail {}", final_path.display()))?;
    Ok(Thumbnail {
        filename,
        checksum: sha256_hex(&bytes),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_clamps_timestamps() {
        assert_eq!(parse_timestamp("10%", Some(100.0)).unwrap(), 10.0);
        assert_eq!(parse_timestamp("12.5", Some(100.0)).unwrap(), 12.5);
        assert_eq!(parse_timestamp("01:30", Some(100.0)).unwrap(), 90.0);
        assert_eq!(parse_timestamp("1:00:00", Some(3600.0)).unwrap(), 3600.0);
        assert_eq!(parse_timestamp("500", Some(100.0)).unwrap(), 100.0);
        assert!(parse_timestamp("-1", Some(100.0)).is_err());
        assert!(parse_timestamp("10%", None).is_err());
        assert_eq!(default_timestamp(Some(100.0)), 10.0);
    }
}
