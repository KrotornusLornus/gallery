use crate::config::Config;
use crate::library::{Library, Video, now_unix, parse_folder_path};
use crate::media::{self, ThumbFormat};
use anyhow::{Context, Result, anyhow, bail};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub const DOWNLOAD_DEFAULT_HEIGHT: u32 = 480;

/// Download quality menu order: 480p (default), Best/no cap, Audio only,
/// 2160p, 1080p, 720p, 360p, 240p. Height 0 is the audio-only sentinel.
pub const DOWNLOAD_QUALITY_PRESETS: &[Option<u32>] = &[
    Some(480),
    None,
    Some(0),
    Some(2160),
    Some(1080),
    Some(720),
    Some(360),
    Some(240),
];

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

pub fn quality_label(height: Option<u32>) -> String {
    match height {
        Some(0) => "Audio only".to_string(),
        Some(height) => format!("{height}p"),
        None => "Best (no cap)".to_string(),
    }
}

pub fn format_selector(max_height: Option<u32>) -> String {
    match max_height {
        Some(0) => "bestaudio/best".to_string(),
        Some(height) if height > 0 => {
            format!("bestvideo[height<={height}]+bestaudio/best[height<={height}]/best")
        }
        _ => "bestvideo+bestaudio/best".to_string(),
    }
}

pub fn playback_format_selector(max_height: u32) -> String {
    if max_height == 0 {
        format_selector(None)
    } else {
        format_selector(Some(max_height))
    }
}

pub fn normalize_url(raw: &str) -> Option<String> {
    let cleaned = trim_url(raw);
    if cleaned.is_empty() {
        return None;
    }
    let lower = cleaned.to_ascii_lowercase();
    let scheme_len = if lower.starts_with("https://") {
        8
    } else if lower.starts_with("http://") {
        7
    } else {
        return None;
    };
    let rest = &cleaned[scheme_len..];
    if rest.is_empty() || rest.chars().any(char::is_whitespace) {
        return None;
    }
    let host = rest.split(['/', '?', '#']).next().unwrap_or("");
    if host.is_empty() {
        return None;
    }
    Some(format!(
        "{}{}",
        &cleaned[..scheme_len].to_ascii_lowercase(),
        rest
    ))
}

pub fn extract_urls(text: &str) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut urls = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let lower = line.to_ascii_lowercase();
        let mut cursor = 0usize;
        while cursor < line.len() {
            let Some(start) = next_url_start(&lower, cursor) else {
                break;
            };
            if start > 0 {
                let previous = line[..start].chars().next_back().unwrap_or(' ');
                if previous.is_ascii_alphanumeric() || previous == '_' {
                    cursor = start + 1;
                    continue;
                }
            }
            let mut end = start;
            for (offset, ch) in line[start..].char_indices() {
                if ch.is_whitespace() || matches!(ch, '"' | '\'' | '<' | '>' | '`') {
                    break;
                }
                end = start + offset + ch.len_utf8();
            }
            let candidate = &line[start..end];
            if let Some(url) = normalize_url(candidate) {
                if seen.insert(url.clone()) {
                    urls.push(url);
                }
            }
            cursor = end.max(start + 1);
        }
    }
    urls
}

fn next_url_start(lower: &str, from: usize) -> Option<usize> {
    [
        ("https://", lower.find("https://")),
        ("http://", lower.find("http://")),
    ]
    .into_iter()
    .filter_map(|(_, index)| index.filter(|index| *index >= from))
    .min()
}

fn trim_url(raw: &str) -> &str {
    let mut value = raw
        .trim()
        .trim_matches(|ch| matches!(ch, '"' | '\'' | '<' | '>' | '`'));
    loop {
        let Some(last) = value.chars().next_back() else {
            break;
        };
        let remove = match last {
            '.' | ',' | ';' | ':' | '!' | '?' => true,
            ')' => value.matches(')').count() > value.matches('(').count(),
            ']' => value.matches(']').count() > value.matches('[').count(),
            '}' => value.matches('}').count() > value.matches('{').count(),
            _ => false,
        };
        if remove {
            value = &value[..value.len() - last.len_utf8()];
        } else {
            break;
        }
    }
    value
}

pub fn write_clipboard(text: &str) -> Result<()> {
    let mut child = Command::new("wl-copy")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .context("run wl-copy (is wl-clipboard installed?)")?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(text.as_bytes())
            .context("write text to wl-copy")?;
    }
    let status = child.wait().context("wait for wl-copy")?;
    if !status.success() {
        bail!("wl-copy failed ({status})");
    }
    Ok(())
}

pub fn read_clipboard_urls() -> Result<Vec<String>> {
    let output = Command::new("cliphist")
        .arg("list")
        .stdin(Stdio::null())
        .output()
        .context("run cliphist list (is cliphist installed?)")?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        bail!("cliphist list failed: {}", stderr.trim());
    }

    let mut seen = HashSet::new();
    let mut urls = Vec::new();
    let list = String::from_utf8_lossy(&output.stdout);
    for line in list.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let preview = line
            .split_once('\t')
            .map(|(_, preview)| preview)
            .unwrap_or("");
        if preview.starts_with("[[ binary data") {
            continue;
        }
        if let Ok(text) = decode_cliphist_line(line) {
            for url in extract_urls(&text) {
                if seen.insert(url.clone()) {
                    urls.push(url);
                }
            }
        }
    }
    Ok(urls)
}

fn decode_cliphist_line(line: &str) -> Result<String> {
    let mut child = Command::new("cliphist")
        .arg("decode")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .context("run cliphist decode")?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(line.as_bytes())?;
        stdin.write_all(b"\n")?;
    }
    let output = child.wait_with_output()?;
    if !output.status.success() {
        bail!("cliphist decode failed");
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

#[derive(Debug, Clone)]
struct OnlineMeta {
    key: String,
    url: String,
    title: Option<String>,
    ext: Option<String>,
    format_id: Option<String>,
    duration: Option<f64>,
    width: Option<u32>,
    height: Option<u32>,
    codec: Option<String>,
    size: Option<u64>,
}

pub struct OnlineImportOutcome {
    pub video: Video,
    pub created: bool,
}

pub fn import_url(
    library: &mut Library,
    config: &Config,
    raw_url: &str,
) -> Result<OnlineImportOutcome> {
    import_url_in_folder(library, config, raw_url, None)
}

pub fn import_url_in_folder(
    library: &mut Library,
    config: &Config,
    raw_url: &str,
    folder: Option<&str>,
) -> Result<OnlineImportOutcome> {
    let input_url = normalize_url(raw_url)
        .ok_or_else(|| anyhow!("not an HTTP/HTTPS URL: {}", raw_url.trim()))?;
    let assigned_folder = match folder {
        Some(raw) => {
            parse_folder_path(raw).map_err(|error| anyhow!("invalid folder \"{raw}\": {error}"))?
        }
        None => None,
    };
    let info = fetch_metadata(&input_url)?;
    let meta = parse_metadata(&info, &input_url)?;

    let mut existing = library.get_video(&meta.key)?;
    if existing.is_none() {
        existing = library.find_video_by_url(&input_url)?;
    }
    if existing.is_none() && meta.url != input_url {
        existing = library.find_video_by_url(&meta.url)?;
    }
    let key = existing
        .as_ref()
        .map(|video| video.key.clone())
        .unwrap_or_else(|| meta.key.clone());
    let thumbnail = fetch_thumbnail(config, &key, &input_url)?;
    let now = now_unix();

    if let Some(existing) = existing {
        let mut updated = existing;
        let mut changed = false;
        let mut old_thumb: Option<String> = None;

        if updated.url.as_deref() != Some(meta.url.as_str()) {
            updated.url = Some(meta.url);
            changed = true;
        }
        if meta.title.is_some() && updated.title != meta.title {
            updated.title = meta.title;
            changed = true;
        }
        if meta.ext.is_some() && updated.ext != meta.ext {
            updated.ext = meta.ext;
            changed = true;
        }
        if meta.format_id.is_some() && updated.format_id != meta.format_id {
            updated.format_id = meta.format_id;
            changed = true;
        }
        if meta.duration.is_some() && updated.duration != meta.duration {
            updated.duration = meta.duration;
            changed = true;
        }
        if meta.width.is_some() && updated.width != meta.width {
            updated.width = meta.width;
            changed = true;
        }
        if meta.height.is_some() && updated.height != meta.height {
            updated.height = meta.height;
            changed = true;
        }
        if meta.codec.is_some() && updated.codec != meta.codec {
            updated.codec = meta.codec;
            changed = true;
        }
        if meta.size.is_some() && updated.size != meta.size {
            updated.size = meta.size;
            changed = true;
        }
        if let Some(folder) = assigned_folder.as_deref() {
            if updated.folder.as_deref() != Some(folder) {
                updated.folder = Some(folder.to_string());
                changed = true;
            }
        }
        if let Some(thumb) = thumbnail {
            if updated.thumb_path.as_deref() != Some(thumb.filename.as_str()) {
                old_thumb = updated.thumb_path.clone();
            }
            if updated.thumb_path.as_deref() != Some(thumb.filename.as_str())
                || updated.thumb_checksum.as_deref() != Some(thumb.checksum.as_str())
                || updated.source != "original"
                || updated.frame_timestamp.is_some()
            {
                updated.thumb_path = Some(thumb.filename);
                updated.thumb_checksum = Some(thumb.checksum);
                updated.source = "original".to_string();
                updated.frame_timestamp = None;
                changed = true;
            }
        }
        if changed {
            updated.updated_at = now;
            library.update_video(&updated)?;
            if let Some(old) = old_thumb {
                if updated.thumb_path.as_deref() != Some(old.as_str()) {
                    let _ = fs::remove_file(config.thumb_file(&old));
                }
            }
        }
        let video = library
            .get_video(&key)?
            .ok_or_else(|| anyhow!("record disappeared after update: {key}"))?;
        return Ok(OnlineImportOutcome {
            video,
            created: false,
        });
    }

    let (thumb_path, thumb_checksum) = match thumbnail {
        Some(thumb) => (Some(thumb.filename), Some(thumb.checksum)),
        None => (None, None),
    };
    let video = Video {
        key: key.clone(),
        url: Some(meta.url),
        fingerprint: None,
        title: meta.title,
        ext: meta.ext,
        format_id: meta.format_id,
        thumb_path,
        thumb_checksum,
        source: "original".to_string(),
        frame_timestamp: None,
        duration: meta.duration,
        width: meta.width,
        height: meta.height,
        codec: meta.codec,
        size: meta.size,
        updated_at: now,
        folder: assigned_folder,
        locations: Vec::new(),
    };
    library.insert_video_without_path(&video)?;
    let video = library
        .get_video(&key)?
        .ok_or_else(|| anyhow!("record disappeared after insert: {key}"))?;
    Ok(OnlineImportOutcome {
        video,
        created: true,
    })
}

fn fetch_metadata(url: &str) -> Result<Value> {
    let output = Command::new("yt-dlp")
        .args([
            "--no-playlist",
            "--skip-download",
            "--dump-single-json",
            "--no-warnings",
        ])
        .arg("--")
        .arg(url)
        .stdin(Stdio::null())
        .output()
        .context("run yt-dlp (is yt-dlp installed?)")?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        bail!("yt-dlp metadata failed: {}", first_error_line(&stderr));
    }
    serde_json::from_slice(&output.stdout).context("parse yt-dlp metadata JSON")
}

fn first_error_line(stderr: &str) -> &str {
    stderr
        .lines()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("unknown error")
        .trim()
}

fn parse_metadata(info: &Value, input_url: &str) -> Result<OnlineMeta> {
    let webpage_url = string_field(info, &["webpage_url", "original_url"])
        .and_then(|url| normalize_url(&url))
        .unwrap_or_else(|| input_url.to_string());
    let extractor =
        string_field(info, &["extractor_key", "extractor"]).unwrap_or_else(|| "url".to_string());
    let media_id = string_field(info, &["id"]);
    let key = match media_id.as_deref() {
        Some(id) if !id.is_empty() => format!(
            "online:{}:{}",
            media::sanitize_key(&extractor),
            media::sanitize_key(id)
        ),
        _ => format!("online:url:{}", sha256_hex(webpage_url.as_bytes())),
    };
    let title = string_field(info, &["title"])
        .or_else(|| media_id.clone())
        .or_else(|| Some(webpage_url.clone()));
    let ext = string_field(info, &["ext", "video_ext"]).map(|value| value.to_ascii_lowercase());
    let format_id = string_field(info, &["format_id"]);
    let duration = number_field(info, &["duration"]).filter(|value| *value > 0.0);
    let width = integer_field(info, &["width"]).and_then(|value| u32::try_from(value).ok());
    let height = integer_field(info, &["height"]).and_then(|value| u32::try_from(value).ok());
    let codec = string_field(info, &["vcodec", "video_codec"])
        .filter(|value| !value.eq_ignore_ascii_case("none"));
    let size = integer_field(info, &["filesize", "filesize_approx"]).and_then(|value| {
        u64::try_from(value).ok().or_else(|| {
            info.get("filesize_approx")
                .and_then(Value::as_f64)
                .filter(|value| *value >= 0.0)
                .map(|value| value.round() as u64)
        })
    });
    Ok(OnlineMeta {
        key,
        url: webpage_url,
        title,
        ext,
        format_id,
        duration,
        width,
        height,
        codec,
        size,
    })
}

fn string_field(info: &Value, names: &[&str]) -> Option<String> {
    for name in names {
        match info.get(*name) {
            Some(Value::String(value)) => {
                let value = value.trim();
                if !value.is_empty() {
                    return Some(value.to_string());
                }
            }
            Some(Value::Number(value)) => return Some(value.to_string()),
            _ => {}
        }
    }
    None
}

fn number_field(info: &Value, names: &[&str]) -> Option<f64> {
    for name in names {
        if let Some(value) = info.get(*name).and_then(Value::as_f64) {
            if value.is_finite() {
                return Some(value);
            }
        }
    }
    None
}

fn integer_field(info: &Value, names: &[&str]) -> Option<i64> {
    for name in names {
        match info.get(*name) {
            Some(Value::Number(value)) => {
                if let Some(value) = value.as_i64() {
                    return Some(value);
                }
                if let Some(value) = value.as_u64() {
                    if let Ok(value) = i64::try_from(value) {
                        return Some(value);
                    }
                }
                if let Some(value) = value.as_f64().filter(|value| value.is_finite()) {
                    return Some(value.round() as i64);
                }
            }
            _ => {}
        }
    }
    None
}

fn fetch_thumbnail(config: &Config, key: &str, url: &str) -> Result<Option<media::Thumbnail>> {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or(0);
    let temp_dir = config.cache_dir.join("online-tmp").join(format!(
        "{}-{}-{}",
        std::process::id(),
        stamp,
        TMP_COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&temp_dir)?;
    let result = (|| -> Result<Option<media::Thumbnail>> {
        let output = Command::new("yt-dlp")
            .args([
                "--no-playlist",
                "--skip-download",
                "--write-thumbnail",
                "--no-warnings",
                "-o",
            ])
            .arg(temp_dir.join("cover.%(ext)s"))
            .arg("--")
            .arg(url)
            .stdin(Stdio::null())
            .output()
            .context("run yt-dlp thumbnail download")?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("yt-dlp thumbnail failed: {}", first_error_line(&stderr));
        }
        let mut candidates: Vec<(u8, PathBuf)> = Vec::new();
        for entry in fs::read_dir(&temp_dir)? {
            let path = entry?.path();
            if !path.is_file() {
                continue;
            }
            let priority = match path
                .extension()
                .and_then(|ext| ext.to_str())
                .map(|ext| ext.to_ascii_lowercase())
                .as_deref()
            {
                Some("jpg") | Some("jpeg") => 0,
                Some("png") => 1,
                Some("webp") => 2,
                _ => continue,
            };
            candidates.push((priority, path));
        }
        candidates.sort_by_key(|(priority, path)| (*priority, path.clone()));
        let Some((_, source)) = candidates.first() else {
            return Ok(None);
        };
        let thumb = media::normalize_thumbnail_image(
            source,
            &config.thumbs_dir(),
            key,
            config.thumb_width,
            ThumbFormat::Jpeg,
        )?;
        Ok(Some(thumb))
    })();
    let _ = fs::remove_dir_all(&temp_dir);
    result
}

pub fn download_online_video(
    _config: &Config,
    url: &str,
    max_height: Option<u32>,
    destination: &Path,
) -> Result<PathBuf> {
    fs::create_dir_all(destination)
        .with_context(|| format!("create download folder {}", destination.display()))?;
    let selector = format_selector(max_height);
    let output = Command::new("yt-dlp")
        .args([
            "--no-playlist",
            "--no-progress",
            "--no-warnings",
            "--no-overwrites",
            "--no-simulate",
            "--format",
            &selector,
            "--print",
            "after_move:filepath",
            "-P",
        ])
        .arg(destination)
        .arg("-o")
        .arg("%(title).180B [%(id)s].%(ext)s")
        .arg("--")
        .arg(url)
        .stdin(Stdio::null())
        .output()
        .context("run yt-dlp download (is yt-dlp installed?)")?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        bail!("yt-dlp download failed: {}", first_error_line(&stderr));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let path = stdout
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(PathBuf::from)
        .filter(|path| path.is_file())
        .next_back();
    if let Some(path) = path {
        return Ok(path);
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    bail!(
        "yt-dlp did not report a downloaded file{}",
        if stderr.trim().is_empty() {
            String::new()
        } else {
            format!(": {}", first_error_line(&stderr))
        }
    )
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extract_urls_filters_and_deduplicates() {
        let text = "first https://example.com/a.\n# https://ignored.example/x\n(https://example.com/b), https://example.com/a";
        assert_eq!(
            extract_urls(text),
            vec![
                "https://example.com/a".to_string(),
                "https://example.com/b".to_string()
            ]
        );
    }

    #[test]
    fn download_presets_match_menu_order() {
        assert_eq!(DOWNLOAD_QUALITY_PRESETS[0], Some(DOWNLOAD_DEFAULT_HEIGHT));
        let labels: Vec<String> = DOWNLOAD_QUALITY_PRESETS
            .iter()
            .copied()
            .map(quality_label)
            .collect();
        assert_eq!(
            labels,
            vec![
                "480p",
                "Best (no cap)",
                "Audio only",
                "2160p",
                "1080p",
                "720p",
                "360p",
                "240p"
            ]
        );
        assert_eq!(format_selector(Some(0)), "bestaudio/best");
    }
}
