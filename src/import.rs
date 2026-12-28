use crate::config::Config;
use crate::library::{Library, Video, now_unix};
use crate::media::{self, FingerprintMode, ThumbFormat};
use anyhow::{Context, Result, anyhow, bail};
use std::fs;
use std::path::{Path, PathBuf};
use walkdir::WalkDir;

pub const VIDEO_EXTENSIONS: &[&str] = &[
    "mp4", "mkv", "webm", "avi", "mov", "m4v", "mpg", "mpeg", "ts", "m2ts", "flv", "wmv", "3gp",
    "ogv", "mts", "vob",
];

#[derive(Debug, Default)]
pub struct ScanSummary {
    pub found: usize,
    pub imported: usize,
    pub updated: usize,
    pub moved: usize,
    pub failed: Vec<(PathBuf, String)>,
}

pub struct ImportOutcome {
    pub video: Video,
    pub created: bool,
    pub changed: bool,
}

pub fn is_video_path(path: &Path) -> bool {
    path.extension()
        .and_then(|extension| extension.to_str())
        .map(|extension| extension.to_ascii_lowercase())
        .map(|extension| VIDEO_EXTENSIONS.contains(&extension.as_str()))
        .unwrap_or(false)
}

pub fn import_local_file(
    library: &mut Library,
    config: &Config,
    path: &Path,
) -> Result<ImportOutcome> {
    import_local_file_with(library, config, path, FingerprintMode::HeadTail)
}

pub fn import_local_file_with(
    library: &mut Library,
    config: &Config,
    path: &Path,
    mode: FingerprintMode,
) -> Result<ImportOutcome> {
    import_local_file_core(library, config, path, mode, None)
}

pub fn import_local_file_for_record(
    library: &mut Library,
    config: &Config,
    path: &Path,
    record_key: &str,
) -> Result<ImportOutcome> {
    import_local_file_core(
        library,
        config,
        path,
        FingerprintMode::HeadTail,
        Some(record_key),
    )
}

fn import_local_file_core(
    library: &mut Library,
    config: &Config,
    path: &Path,
    mode: FingerprintMode,
    target_key: Option<&str>,
) -> Result<ImportOutcome> {
    let canonical = fs::canonicalize(path)
        .with_context(|| format!("cannot access video {}", path.display()))?;
    let metadata = fs::metadata(&canonical)?;
    if !metadata.is_file() {
        bail!("not a file: {}", canonical.display());
    }
    let size = metadata.len();
    let path_text = canonical.to_string_lossy().into_owned();

    let info = media::probe(&canonical)?;
    let fingerprint = media::fingerprint(&canonical, &info, size, mode)?;
    let local_key = format!("local:{fingerprint}");
    let now = now_unix();

    let owner = library.location_owner(&path_text)?;
    let key = if let Some(target) = target_key {
        if let Some(owner) = owner.as_deref() {
            if owner != target {
                let local_only = library
                    .get_video(owner)?
                    .map(|video| video.url.is_none())
                    .unwrap_or(false);
                if local_only {
                    library.merge_local_record_into(target, owner)?;
                } else {
                    bail!(
                        "path already belongs to a different record: {}",
                        canonical.display()
                    );
                }
            }
        }
        target.to_string()
    } else if let Some(owner) = owner {
        owner
    } else if let Some(existing) = library.find_video_by_fingerprint(&fingerprint)? {
        existing.key
    } else {
        local_key
    };

    if target_key.is_some() && library.get_video(&key)?.is_none() {
        bail!("target record not found: {key}");
    }

    let extension = canonical
        .extension()
        .and_then(|extension| extension.to_str())
        .map(|extension| extension.to_ascii_lowercase());
    let default_title = canonical
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("video")
        .to_string();

    if let Some(existing) = library.get_video(&key)? {
        let mut updated = existing.clone();
        let mut changed = false;

        if updated.ext != extension {
            updated.ext = extension;
            changed = true;
        }
        if updated.duration != info.duration {
            updated.duration = info.duration;
            changed = true;
        }
        if updated.width != info.width {
            updated.width = info.width;
            changed = true;
        }
        if updated.height != info.height {
            updated.height = info.height;
            changed = true;
        }
        if updated.codec != info.codec {
            updated.codec = info.codec;
            changed = true;
        }
        if updated.size != Some(size) {
            updated.size = Some(size);
            changed = true;
        }
        if updated.fingerprint.as_deref() != Some(fingerprint.as_str()) {
            updated.fingerprint = Some(fingerprint);
            changed = true;
        }
        if updated.title.is_none() {
            updated.title = Some(default_title);
            changed = true;
        }

        let has_location = updated.locations.iter().any(|loc| loc.path == path_text);
        let has_existing_primary = updated
            .locations
            .iter()
            .any(|loc| loc.is_primary && Path::new(&loc.path).is_file());
        if !has_location {
            if library.add_location(&key, &path_text, !has_existing_primary)? {
                changed = true;
            }
        } else if !has_existing_primary {
            if library.add_location(&key, &path_text, true)? {
                changed = true;
            }
        }

        let thumb_present = updated
            .thumb_path
            .as_deref()
            .map(|name| config.thumb_file(name).is_file())
            .unwrap_or(false);
        if !thumb_present && (info.width.is_some() || info.height.is_some()) {
            let (thumb, effective_ts) = media::generate_thumbnail(
                &canonical,
                &config.thumbs_dir(),
                &key,
                updated.duration,
                media::default_timestamp(updated.duration),
                config.thumb_width,
                ThumbFormat::Jpeg,
            )?;
            if let Some(old_name) = updated.thumb_path.as_deref() {
                if old_name != thumb.filename {
                    let _ = fs::remove_file(config.thumb_file(old_name));
                }
            }
            updated.thumb_path = Some(thumb.filename);
            updated.thumb_checksum = Some(thumb.checksum);
            updated.source = "frame".to_string();
            updated.frame_timestamp = Some(effective_ts);
            changed = true;
        }

        if changed {
            updated.updated_at = now;
            library.update_video(&updated)?;
        }
        let video = library
            .get_video(&key)?
            .ok_or_else(|| anyhow!("record disappeared after update: {key}"))?;
        return Ok(ImportOutcome {
            video,
            created: false,
            changed,
        });
    }

    let (thumb, effective_ts) = media::generate_thumbnail(
        &canonical,
        &config.thumbs_dir(),
        &key,
        info.duration,
        media::default_timestamp(info.duration),
        config.thumb_width,
        ThumbFormat::Jpeg,
    )?;

    let video = Video {
        key: key.clone(),
        url: None,
        fingerprint: Some(fingerprint),
        title: Some(default_title),
        ext: extension,
        format_id: None,
        thumb_path: Some(thumb.filename.clone()),
        thumb_checksum: Some(thumb.checksum.clone()),
        source: "frame".to_string(),
        frame_timestamp: Some(effective_ts),
        duration: info.duration,
        width: info.width,
        height: info.height,
        codec: info.codec,
        size: Some(size),
        updated_at: now,
        folder: None,
        locations: Vec::new(),
    };

    if let Err(error) = library.insert_video(&video, &path_text) {
        let _ = fs::remove_file(config.thumb_file(&thumb.filename));
        return Err(error);
    }

    let video = library
        .get_video(&key)?
        .ok_or_else(|| anyhow!("record disappeared after insert: {key}"))?;
    Ok(ImportOutcome {
        video,
        created: true,
        changed: false,
    })
}

pub fn ensure_thumbnail(
    library: &mut Library,
    config: &Config,
    video: &Video,
) -> Result<Option<Video>> {
    if let Some(name) = video.thumb_path.as_deref() {
        if config.thumb_file(name).is_file() {
            return Ok(None);
        }
    }
    let Some(local_path) = video.existing_local_path() else {
        return Ok(None);
    };
    let (thumb, effective_ts) = media::generate_thumbnail(
        Path::new(local_path),
        &config.thumbs_dir(),
        &video.key,
        video.duration,
        media::default_timestamp(video.duration),
        config.thumb_width,
        ThumbFormat::Jpeg,
    )?;
    if let Some(old_name) = video.thumb_path.as_deref() {
        if old_name != thumb.filename {
            let _ = fs::remove_file(config.thumb_file(old_name));
        }
    }
    let mut updated = video.clone();
    updated.thumb_path = Some(thumb.filename);
    updated.thumb_checksum = Some(thumb.checksum);
    updated.source = "frame".to_string();
    updated.frame_timestamp = Some(effective_ts);
    updated.updated_at = now_unix();
    library.update_video(&updated)?;
    Ok(Some(library.get_video(&video.key)?.ok_or_else(|| {
        anyhow!("record disappeared after thumbnail refresh: {}", video.key)
    })?))
}

pub fn scan_folder(library: &mut Library, config: &Config, dir: &Path) -> Result<ScanSummary> {
    let dir =
        fs::canonicalize(dir).with_context(|| format!("cannot open folder {}", dir.display()))?;
    if !dir.is_dir() {
        bail!("not a folder: {}", dir.display());
    }

    let mut summary = ScanSummary::default();

    let mut stale_locations: Vec<(String, String)> = Vec::new();
    for video in library.list_videos()? {
        for location in &video.locations {
            let path = Path::new(&location.path);
            if path.starts_with(&dir) && !path.is_file() {
                stale_locations.push((video.key.clone(), location.path.clone()));
            }
        }
    }

    let mut files: Vec<PathBuf> = Vec::new();
    let walker = WalkDir::new(&dir)
        .follow_links(false)
        .into_iter()
        .filter_entry(|entry| {
            entry.depth() == 0 || !entry.file_name().to_string_lossy().starts_with('.')
        });
    for entry in walker {
        match entry {
            Ok(entry) => {
                if entry.file_type().is_file() && is_video_path(entry.path()) {
                    files.push(entry.into_path());
                }
            }
            Err(error) => {
                let path = error.path().unwrap_or(&dir).to_path_buf();
                summary.failed.push((path, error.to_string()));
            }
        }
    }
    files.sort();
    summary.found = files.len();

    for file in &files {
        match import_local_file(library, config, file) {
            Ok(outcome) => {
                if outcome.created {
                    summary.imported += 1;
                } else if outcome.changed {
                    summary.updated += 1;
                }
            }
            Err(error) => summary.failed.push((file.clone(), format!("{error:#}"))),
        }
    }

    for (key, old_path) in stale_locations {
        let Some(video) = library.get_video(&key)? else {
            continue;
        };
        let replaced = video.locations.iter().any(|location| {
            let path = Path::new(&location.path);
            location.path != old_path && path.is_file() && path.starts_with(&dir)
        });
        if replaced && library.remove_location(&key, &old_path)? {
            summary.moved += 1;
        }
    }

    Ok(summary)
}

pub fn format_scan_summary(summary: &ScanSummary) -> String {
    let mut message = format!(
        "Scanned: {} found, {} imported, {} updated, {} moved",
        summary.found, summary.imported, summary.updated, summary.moved
    );
    if let Some((path, error)) = summary.failed.first() {
        let first_line = error.lines().next().unwrap_or("").trim();
        message.push_str(&format!(
            ", {} failed ({}: {})",
            summary.failed.len(),
            path.display(),
            first_line
        ));
    }
    message
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn scan_imports_and_detects_move() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let base =
            std::env::temp_dir().join(format!("gallery-test-{}-{}", std::process::id(), unique));
        let videos_root = base.join("videos");
        fs::create_dir_all(&videos_root).unwrap();
        let config = Config {
            data_dir: base.join("data"),
            cache_dir: base.join("cache"),
            videos_root: videos_root.clone(),
            thumb_width: 160,
            thumb_size: 190,
            max_playback_height: 720,
            min_thumb_size: 60,
            thumb_step: 20,
        };
        config.ensure_dirs().unwrap();

        let clip = videos_root.join("clip.mp4");
        let status = Command::new("ffmpeg")
            .args([
                "-v",
                "error",
                "-y",
                "-f",
                "lavfi",
                "-i",
                "testsrc=duration=1:size=160x120:rate=10",
                "-c:v",
                "mpeg4",
                "-q:v",
                "5",
            ])
            .arg(&clip)
            .status()
            .unwrap();
        assert!(status.success(), "failed to generate test clip");

        let mut library = Library::open(&config.db_path()).unwrap();

        let first = scan_folder(&mut library, &config, &videos_root).unwrap();
        assert_eq!(first.found, 1);
        assert_eq!(first.imported, 1);
        assert!(first.failed.is_empty());
        let videos = library.list_videos().unwrap();
        assert_eq!(videos.len(), 1);
        let key = videos[0].key.clone();
        let thumb_name = videos[0].thumb_path.clone().unwrap();
        assert!(config.thumb_file(&thumb_name).is_file());

        let second = scan_folder(&mut library, &config, &videos_root).unwrap();
        assert_eq!(second.imported, 0);
        assert_eq!(second.updated, 0);
        assert_eq!(second.moved, 0);

        let renamed = videos_root.join("renamed.mp4");
        fs::rename(&clip, &renamed).unwrap();
        let third = scan_folder(&mut library, &config, &videos_root).unwrap();
        assert_eq!(third.imported, 0);
        assert_eq!(third.moved, 1);
        let videos = library.list_videos().unwrap();
        assert_eq!(videos.len(), 1);
        assert_eq!(videos[0].key, key);
        assert_eq!(videos[0].locations.len(), 1);
        assert_eq!(
            videos[0].locations[0].path,
            fs::canonicalize(&renamed).unwrap().to_string_lossy()
        );

        let _ = fs::remove_dir_all(&base);
    }
}
