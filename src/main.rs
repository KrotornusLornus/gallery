use gallery::config::Config;
use gallery::library::Library;
use gallery::tui;

fn main() {
    if let Err(error) = run() {
        eprintln!("gallery: {error:#}");
        std::process::exit(1);
    }
}

fn run() -> anyhow::Result<()> {
    let config = Config::load();
    config.ensure_dirs()?;
    let library = Library::open(&config.db_path())?;
    tui::run(config, library)
}
