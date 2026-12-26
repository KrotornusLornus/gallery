use anyhow::Result;
use std::env;
use std::fs;
use std::path::PathBuf;

#[derive(Debug, Clone)]
pub struct Config {
    pub data_dir: PathBuf,
    pub cache_dir: PathBuf,
    pub videos_root: PathBuf,
    pub thumb_width: u32,
    pub thumb_size: u16,
    pub max_playback_height: u32,
    pub min_thumb_size: u16,
    pub thumb_step: u16,
}

impl Config {
    pub fn load() -> Self {
        let data_dir = env_path("GALLERY_DATA_DIR")
            .or_else(|| dirs::data_dir().map(|dir| dir.join("gallery")))
            .unwrap_or_else(|| PathBuf::from("gallery-data"));
        let cache_dir = env_path("GALLERY_CACHE_DIR")
            .or_else(|| dirs::cache_dir().map(|dir| dir.join("gallery")))
            .unwrap_or_else(|| PathBuf::from("gallery-cache"));
        let videos_root = env_path("GALLERY_VIDEOS_ROOT")
            .or_else(dirs::video_dir)
            .or_else(|| dirs::home_dir().map(|home| home.join("Videos")))
            .unwrap_or_else(|| PathBuf::from("Videos"));
        let thumb_width = env_parse("GALLERY_THUMB_WIDTH").unwrap_or(480).max(16);
        let thumb_size = env_parse("GALLERY_THUMB_SIZE").unwrap_or(190).max(60);
        let max_playback_height = env_parse("GALLERY_MAX_PLAYBACK_HEIGHT").unwrap_or(720);

        Self {
            data_dir,
            cache_dir,
            videos_root,
            thumb_width,
            thumb_size,
            max_playback_height,
            min_thumb_size: 60,
            thumb_step: 20,
        }
    }

    pub fn db_path(&self) -> PathBuf {
        self.data_dir.join("library.db")
    }

    pub fn thumbs_dir(&self) -> PathBuf {
        self.cache_dir.join("thumbs")
    }

    pub fn thumb_file(&self, name: &str) -> PathBuf {
        self.thumbs_dir().join(name)
    }

    pub fn ensure_dirs(&self) -> Result<()> {
        fs::create_dir_all(&self.data_dir)?;
        fs::create_dir_all(self.thumbs_dir())?;
        if !self.videos_root.exists() {
            fs::create_dir_all(&self.videos_root)?;
        }
        Ok(())
    }
}

fn env_path(name: &str) -> Option<PathBuf> {
    env::var_os(name)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

fn env_parse<T: std::str::FromStr>(name: &str) -> Option<T> {
    env::var(name).ok()?.trim().parse().ok()
}
