use anyhow::{Context, Result, bail};
use rusqlite::{Connection, OptionalExtension, Row, params};
use std::fs;
use std::path::Path;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub fn now_unix() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_secs() as i64)
        .unwrap_or(0)
}

pub fn parse_folder_path(raw: &str) -> std::result::Result<Option<String>, &'static str> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    if trimmed.starts_with('/') || trimmed.starts_with('~') {
        return Err("folder must be relative to the videos root");
    }
    if trimmed.contains('\0') {
        return Err("invalid folder path");
    }
    let normalized = trimmed.replace('\\', "/");
    let mut parts = Vec::new();
    for part in normalized.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            return Err("folder cannot contain ..");
        }
        parts.push(part);
    }
    if parts.is_empty() {
        Ok(None)
    } else {
        Ok(Some(parts.join("/")))
    }
}

#[derive(Debug, Clone)]
pub struct Location {
    pub path: String,
    pub is_primary: bool,
}

#[derive(Debug, Clone)]
pub struct Video {
    pub key: String,
    pub url: Option<String>,
    pub fingerprint: Option<String>,
    pub title: Option<String>,
    pub ext: Option<String>,
    pub format_id: Option<String>,
    pub thumb_path: Option<String>,
    pub thumb_checksum: Option<String>,
    pub source: String,
    pub frame_timestamp: Option<f64>,
    pub duration: Option<f64>,
    pub width: Option<u32>,
    pub height: Option<u32>,
    pub codec: Option<String>,
    pub size: Option<u64>,
    pub updated_at: i64,
    pub folder: Option<String>,
    pub locations: Vec<Location>,
}

impl Video {
    pub fn primary_path(&self) -> Option<&str> {
        self.locations
            .iter()
            .find(|location| location.is_primary)
            .or_else(|| self.locations.first())
            .map(|location| location.path.as_str())
    }

    pub fn existing_local_path(&self) -> Option<&str> {
        self.locations
            .iter()
            .find(|location| location.is_primary && Path::new(&location.path).is_file())
            .or_else(|| {
                self.locations
                    .iter()
                    .find(|location| Path::new(&location.path).is_file())
            })
            .map(|location| location.path.as_str())
    }

    pub fn display_title(&self) -> String {
        if let Some(title) = self
            .title
            .as_deref()
            .filter(|title| !title.trim().is_empty())
        {
            return title.to_string();
        }
        if let Some(path) = self.primary_path() {
            if let Some(name) = Path::new(path).file_name() {
                return name.to_string_lossy().into_owned();
            }
        }
        self.key.clone()
    }
}

const VIDEO_COLUMNS: &str = "key, url, fingerprint, title, ext, format_id, thumb_path, \
    thumb_checksum, source, frame_timestamp, duration, width, height, codec, size, updated_at, folder";

pub struct Library {
    conn: Connection,
}

impl Library {
    pub fn open(path: &Path) -> Result<Self> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)
                .with_context(|| format!("create library directory {}", parent.display()))?;
        }
        let conn =
            Connection::open(path).with_context(|| format!("open library {}", path.display()))?;
        conn.busy_timeout(Duration::from_secs(5))?;
        let library = Self { conn };
        library.migrate()?;
        Ok(library)
    }

    fn migrate(&self) -> Result<()> {
        self.conn.execute_batch(
            "
            PRAGMA foreign_keys = ON;
            PRAGMA journal_mode = WAL;

            CREATE TABLE IF NOT EXISTS videos (
                key TEXT PRIMARY KEY,
                url TEXT,
                fingerprint TEXT,
                title TEXT,
                ext TEXT,
                format_id TEXT,
                thumb_path TEXT,
                thumb_checksum TEXT,
                source TEXT NOT NULL DEFAULT 'frame',
                frame_timestamp REAL,
                duration REAL,
                width INTEGER,
                height INTEGER,
                codec TEXT,
                size INTEGER,
                updated_at INTEGER NOT NULL,
                folder TEXT
            );

            CREATE INDEX IF NOT EXISTS idx_videos_fingerprint ON videos(fingerprint);

            CREATE TABLE IF NOT EXISTS locations (
                video_key TEXT NOT NULL REFERENCES videos(key) ON DELETE CASCADE,
                path TEXT NOT NULL,
                is_primary INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY (video_key, path)
            );

            CREATE UNIQUE INDEX IF NOT EXISTS idx_locations_path ON locations(path);
            CREATE UNIQUE INDEX IF NOT EXISTS idx_locations_primary
                ON locations(video_key) WHERE is_primary = 1;
            ",
        )?;
        Ok(())
    }

    fn attach_locations(&self, mut video: Video) -> Result<Video> {
        let mut stmt = self.conn.prepare(
            "SELECT path, is_primary FROM locations WHERE video_key = ?1 \
             ORDER BY is_primary DESC, path ASC",
        )?;
        let rows = stmt.query_map(params![video.key], |row| {
            Ok(Location {
                path: row.get(0)?,
                is_primary: row.get::<_, i64>(1)? != 0,
            })
        })?;
        video.locations = rows.collect::<rusqlite::Result<Vec<_>>>()?;
        Ok(video)
    }

    pub fn list_videos(&self) -> Result<Vec<Video>> {
        let sql = format!("SELECT {VIDEO_COLUMNS} FROM videos ORDER BY updated_at DESC, key ASC");
        let mut stmt = self.conn.prepare(&sql)?;
        let rows = stmt.query_map([], row_to_video)?;
        let mut videos = rows.collect::<rusqlite::Result<Vec<_>>>()?;
        for video in &mut videos {
            let locations = self.locations_for(&video.key)?;
            video.locations = locations;
        }
        Ok(videos)
    }

    fn locations_for(&self, key: &str) -> Result<Vec<Location>> {
        let mut stmt = self.conn.prepare(
            "SELECT path, is_primary FROM locations WHERE video_key = ?1 \
             ORDER BY is_primary DESC, path ASC",
        )?;
        let rows = stmt.query_map(params![key], |row| {
            Ok(Location {
                path: row.get(0)?,
                is_primary: row.get::<_, i64>(1)? != 0,
            })
        })?;
        Ok(rows.collect::<rusqlite::Result<Vec<_>>>()?)
    }

    pub fn get_video(&self, key: &str) -> Result<Option<Video>> {
        let sql = format!("SELECT {VIDEO_COLUMNS} FROM videos WHERE key = ?1");
        let mut stmt = self.conn.prepare(&sql)?;
        let video = stmt.query_row(params![key], row_to_video).optional()?;
        match video {
            Some(video) => Ok(Some(self.attach_locations(video)?)),
            None => Ok(None),
        }
    }

    pub fn location_owner(&self, path: &str) -> Result<Option<String>> {
        let owner = self
            .conn
            .query_row(
                "SELECT video_key FROM locations WHERE path = ?1",
                params![path],
                |row| row.get(0),
            )
            .optional()?;
        Ok(owner)
    }

    pub fn find_video_by_fingerprint(&self, fingerprint: &str) -> Result<Option<Video>> {
        let sql = format!(
            "SELECT {VIDEO_COLUMNS} FROM videos WHERE fingerprint = ?1 \
             ORDER BY (url IS NOT NULL) DESC, (key LIKE 'online:%') DESC, updated_at DESC LIMIT 1"
        );
        let mut stmt = self.conn.prepare(&sql)?;
        let video = stmt
            .query_row(params![fingerprint], row_to_video)
            .optional()?;
        match video {
            Some(video) => Ok(Some(self.attach_locations(video)?)),
            None => Ok(None),
        }
    }

    pub fn find_video_by_url(&self, url: &str) -> Result<Option<Video>> {
        let sql = format!(
            "SELECT {VIDEO_COLUMNS} FROM videos WHERE url = ?1 \
             ORDER BY (key LIKE 'online:%') DESC, updated_at DESC LIMIT 1"
        );
        let mut stmt = self.conn.prepare(&sql)?;
        let video = stmt.query_row(params![url], row_to_video).optional()?;
        match video {
            Some(video) => Ok(Some(self.attach_locations(video)?)),
            None => Ok(None),
        }
    }

    pub fn insert_video(&mut self, video: &Video, primary_path: &str) -> Result<()> {
        self.insert_video_record(video, Some(primary_path))
    }

    pub fn insert_video_without_path(&mut self, video: &Video) -> Result<()> {
        self.insert_video_record(video, None)
    }

    fn insert_video_record(&mut self, video: &Video, primary_path: Option<&str>) -> Result<()> {
        let tx = self.conn.transaction()?;
        tx.execute(
            "INSERT INTO videos (key, url, fingerprint, title, ext, format_id, thumb_path, \
             thumb_checksum, source, frame_timestamp, duration, width, height, codec, size, \
             updated_at, folder) \
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15, ?16, ?17)",
            params![
                video.key,
                video.url,
                video.fingerprint,
                video.title,
                video.ext,
                video.format_id,
                video.thumb_path,
                video.thumb_checksum,
                video.source,
                video.frame_timestamp,
                video.duration,
                video.width.map(i64::from),
                video.height.map(i64::from),
                video.codec,
                video.size.map(|size| size as i64),
                video.updated_at,
                video.folder,
            ],
        )?;
        if let Some(primary_path) = primary_path {
            tx.execute(
                "INSERT INTO locations (video_key, path, is_primary) VALUES (?1, ?2, 1)",
                params![video.key, primary_path],
            )?;
        }
        tx.commit()?;
        Ok(())
    }

    pub fn merge_local_record_into(&mut self, target_key: &str, source_key: &str) -> Result<()> {
        if target_key == source_key {
            return Ok(());
        }
        let tx = self.conn.transaction()?;
        let source: Option<Option<String>> = tx
            .query_row(
                "SELECT url FROM videos WHERE key = ?1",
                params![source_key],
                |row| row.get(0),
            )
            .optional()?;
        let Some(source_url) = source else {
            bail!("source record not found: {source_key}");
        };
        if source_url.is_some() {
            bail!("cannot merge online record {source_key} into {target_key}");
        }
        let target_exists: i64 = tx.query_row(
            "SELECT COUNT(*) FROM videos WHERE key = ?1",
            params![target_key],
            |row| row.get(0),
        )?;
        if target_exists == 0 {
            bail!("target record not found: {target_key}");
        }
        let target_has_primary: i64 = tx.query_row(
            "SELECT COUNT(*) FROM locations WHERE video_key = ?1 AND is_primary = 1",
            params![target_key],
            |row| row.get(0),
        )?;
        let mut stmt = tx.prepare(
            "SELECT path, is_primary FROM locations WHERE video_key = ?1 \
             ORDER BY is_primary DESC, path ASC",
        )?;
        let rows = stmt.query_map(params![source_key], |row| {
            Ok((row.get::<_, String>(0)?, row.get::<_, i64>(1)? != 0))
        })?;
        let source_locations = rows.collect::<rusqlite::Result<Vec<_>>>()?;
        drop(stmt);
        tx.execute(
            "DELETE FROM locations WHERE video_key = ?1",
            params![source_key],
        )?;
        let mut assigned_primary = target_has_primary > 0;
        for (path, was_primary) in source_locations {
            let primary = !assigned_primary && was_primary;
            if !assigned_primary && primary {
                assigned_primary = true;
            }
            tx.execute(
                "INSERT INTO locations (video_key, path, is_primary) VALUES (?1, ?2, ?3)",
                params![target_key, path, primary as i64],
            )?;
        }
        tx.execute("DELETE FROM videos WHERE key = ?1", params![source_key])?;
        tx.commit()?;
        Ok(())
    }

    pub fn update_video(&mut self, video: &Video) -> Result<()> {
        let changed = self.conn.execute(
            "UPDATE videos SET url = ?2, fingerprint = ?3, title = ?4, ext = ?5, \
             format_id = ?6, thumb_path = ?7, thumb_checksum = ?8, source = ?9, \
             frame_timestamp = ?10, duration = ?11, width = ?12, height = ?13, codec = ?14, \
             size = ?15, updated_at = ?16, folder = ?17 WHERE key = ?1",
            params![
                video.key,
                video.url,
                video.fingerprint,
                video.title,
                video.ext,
                video.format_id,
                video.thumb_path,
                video.thumb_checksum,
                video.source,
                video.frame_timestamp,
                video.duration,
                video.width.map(i64::from),
                video.height.map(i64::from),
                video.codec,
                video.size.map(|size| size as i64),
                video.updated_at,
                video.folder,
            ],
        )?;
        if changed == 0 {
            bail!("record not found: {}", video.key);
        }
        Ok(())
    }

    pub fn set_video_folder(
        &mut self,
        key: &str,
        folder: Option<&str>,
        updated_at: i64,
    ) -> Result<()> {
        let changed = self.conn.execute(
            "UPDATE videos SET folder = ?2, updated_at = ?3 WHERE key = ?1",
            params![key, folder, updated_at],
        )?;
        if changed == 0 {
            bail!("record not found: {key}");
        }
        Ok(())
    }

    pub fn relocate_video_location(
        &mut self,
        key: &str,
        old_path: &str,
        new_path: &str,
        folder: Option<&str>,
        updated_at: i64,
    ) -> Result<()> {
        let tx = self.conn.transaction()?;
        let changed = tx.execute(
            "UPDATE locations SET path = ?3 WHERE video_key = ?1 AND path = ?2",
            params![key, old_path, new_path],
        )?;
        if changed == 0 {
            bail!("location not found for {key}: {old_path}");
        }
        let changed = tx.execute(
            "UPDATE videos SET folder = ?2, updated_at = ?3 WHERE key = ?1",
            params![key, folder, updated_at],
        )?;
        if changed == 0 {
            bail!("record not found: {key}");
        }
        tx.commit()?;
        Ok(())
    }

    pub fn add_location(&mut self, key: &str, path: &str, make_primary: bool) -> Result<bool> {
        let tx = self.conn.transaction()?;
        let existing_primary: Option<i64> = tx
            .query_row(
                "SELECT is_primary FROM locations WHERE video_key = ?1 AND path = ?2",
                params![key, path],
                |row| row.get(0),
            )
            .optional()?;

        let mut changed = false;
        if let Some(is_primary) = existing_primary {
            if make_primary && is_primary == 0 {
                tx.execute(
                    "UPDATE locations SET is_primary = 0 WHERE video_key = ?1",
                    params![key],
                )?;
                tx.execute(
                    "UPDATE locations SET is_primary = 1 WHERE video_key = ?1 AND path = ?2",
                    params![key, path],
                )?;
                changed = true;
            }
        } else {
            let owner: Option<String> = tx
                .query_row(
                    "SELECT video_key FROM locations WHERE path = ?1",
                    params![path],
                    |row| row.get(0),
                )
                .optional()?;
            if let Some(owner) = owner {
                if owner != key {
                    bail!("path already belongs to a different record: {path}");
                }
            }

            let primary_count: i64 = tx.query_row(
                "SELECT COUNT(*) FROM locations WHERE video_key = ?1 AND is_primary = 1",
                params![key],
                |row| row.get(0),
            )?;
            let set_primary = make_primary || primary_count == 0;
            if set_primary && primary_count > 0 {
                tx.execute(
                    "UPDATE locations SET is_primary = 0 WHERE video_key = ?1",
                    params![key],
                )?;
            }
            tx.execute(
                "INSERT INTO locations (video_key, path, is_primary) VALUES (?1, ?2, ?3)",
                params![key, path, set_primary as i64],
            )?;
            changed = true;
        }

        tx.commit()?;
        Ok(changed)
    }

    pub fn delete_video(&mut self, key: &str) -> Result<bool> {
        let changed = self
            .conn
            .execute("DELETE FROM videos WHERE key = ?1", params![key])?;
        Ok(changed > 0)
    }

    pub fn remove_location(&mut self, key: &str, path: &str) -> Result<bool> {
        let tx = self.conn.transaction()?;
        let existing_primary: Option<i64> = tx
            .query_row(
                "SELECT is_primary FROM locations WHERE video_key = ?1 AND path = ?2",
                params![key, path],
                |row| row.get(0),
            )
            .optional()?;
        let Some(is_primary) = existing_primary else {
            return Ok(false);
        };

        tx.execute(
            "DELETE FROM locations WHERE video_key = ?1 AND path = ?2",
            params![key, path],
        )?;
        if is_primary != 0 {
            tx.execute(
                "UPDATE locations SET is_primary = 1 WHERE video_key = ?1 AND path = \
                 (SELECT path FROM locations WHERE video_key = ?1 ORDER BY path ASC LIMIT 1)",
                params![key],
            )?;
        }
        tx.commit()?;
        Ok(true)
    }
}

fn row_to_video(row: &Row<'_>) -> rusqlite::Result<Video> {
    Ok(Video {
        key: row.get(0)?,
        url: row.get(1)?,
        fingerprint: row.get(2)?,
        title: row.get(3)?,
        ext: row.get(4)?,
        format_id: row.get(5)?,
        thumb_path: row.get(6)?,
        thumb_checksum: row.get(7)?,
        source: row.get(8)?,
        frame_timestamp: row.get(9)?,
        duration: row.get(10)?,
        width: row
            .get::<_, Option<i64>>(11)?
            .map(|value| value.max(0) as u32),
        height: row
            .get::<_, Option<i64>>(12)?
            .map(|value| value.max(0) as u32),
        codec: row.get(13)?,
        size: row
            .get::<_, Option<i64>>(14)?
            .map(|value| value.max(0) as u64),
        updated_at: row.get(15)?,
        folder: row.get(16)?,
        locations: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_relative_folder_paths() {
        assert_eq!(parse_folder_path("  ").unwrap(), None);
        assert_eq!(parse_folder_path("./").unwrap(), None);
        assert_eq!(
            parse_folder_path(" Tutorials\\Rust/./intro/ ").unwrap(),
            Some("Tutorials/Rust/intro".to_string())
        );
        assert!(parse_folder_path("/tmp/videos").is_err());
        assert!(parse_folder_path("~/Videos").is_err());
        assert!(parse_folder_path("Tutorials/../escape").is_err());
    }
}
