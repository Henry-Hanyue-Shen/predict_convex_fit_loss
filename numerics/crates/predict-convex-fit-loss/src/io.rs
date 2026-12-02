//! Portable JSON and CSV output. Paths are relative to the workspace root by default.
use anyhow::{Context, Result};
use serde_json::Value;
use std::{collections::BTreeSet, fs, path::PathBuf};

pub fn output_root() -> PathBuf {
    std::env::var_os("PCFL_OUTPUT_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("output"))
}

pub fn item_dir(item: &str) -> Result<PathBuf> {
    let path = output_root().join(item);
    fs::create_dir_all(&path).with_context(|| format!("create {}", path.display()))?;
    Ok(path)
}

/// Always produce both formats. An array of records becomes a rectangular table;
/// nested fields are JSON cells. Other objects use lossless JSON-pointer/value rows.
pub fn write_output(item: &str, stem: &str, value: &Value) -> Result<()> {
    let dir = item_dir(item)?;
    fs::write(
        dir.join(format!("{stem}.json")),
        serde_json::to_string_pretty(value)? + "\n",
    )?;
    let mut csv = csv::Writer::from_path(dir.join(format!("{stem}.csv")))?;
    if let Some(rows) = value
        .as_array()
        .filter(|rows| rows.iter().all(Value::is_object))
    {
        let keys: BTreeSet<String> = rows
            .iter()
            .flat_map(|r| r.as_object().unwrap().keys().cloned())
            .collect();
        csv.write_record(keys.iter())?;
        for row in rows {
            csv.write_record(keys.iter().map(|k| cell(&row[k])))?;
        }
    } else {
        csv.write_record(["json_pointer", "value"])?;
        let mut flattened = Vec::new();
        flatten("", value, &mut flattened);
        for (key, val) in flattened {
            csv.write_record([key, val])?;
        }
    }
    csv.flush()?;
    Ok(())
}

fn cell(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        Value::Null => String::new(),
        _ => v.to_string(),
    }
}

fn flatten(prefix: &str, v: &Value, out: &mut Vec<(String, String)>) {
    match v {
        Value::Object(m) => {
            for (k, v) in m {
                flatten(
                    &format!("{prefix}/{}", k.replace('~', "~0").replace('/', "~1")),
                    v,
                    out,
                );
            }
        }
        Value::Array(a) => {
            for (i, v) in a.iter().enumerate() {
                flatten(&format!("{prefix}/{i}"), v, out);
            }
        }
        _ => out.push((prefix.to_owned(), cell(v))),
    }
}

pub fn read_output(item: &str, stem: &str) -> Result<Value> {
    let path = output_root().join(item).join(format!("{stem}.json"));
    serde_json::from_str(
        &fs::read_to_string(&path)
            .with_context(|| format!("read {}; run {item} first", path.display()))?,
    )
    .with_context(|| format!("parse {}", path.display()))
}

pub fn number(value: &Value) -> Result<f64> {
    let x = match value {
        Value::String(s) => s.parse::<f64>()?,
        _ => value.as_f64().context("expected numeric value")?,
    };
    anyhow::ensure!(x.is_finite(), "nonfinite numerical output");
    Ok(x)
}

pub fn machine() -> Value {
    fn command(name: &str, args: &[&str]) -> Option<String> {
        let output = std::process::Command::new(name).args(args).output().ok()?;
        output
            .status
            .success()
            .then(|| String::from_utf8_lossy(&output.stdout).trim().to_owned())
    }
    let cpu = if cfg!(target_os = "linux") {
        fs::read_to_string("/proc/cpuinfo").ok().and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split_once(':'))
                .map(|(_, s)| s.trim().to_owned())
        })
    } else if cfg!(target_os = "macos") {
        command("sysctl", &["-n", "machdep.cpu.brand_string"])
    } else {
        std::env::var("PROCESSOR_IDENTIFIER").ok()
    };
    // Shared machines: the load average at the start of a run qualifies its timings.
    let load_average = fs::read_to_string("/proc/loadavg")
        .ok()
        .map(|s| s.split_whitespace().take(3).collect::<Vec<_>>().join(" "));
    let os_release = fs::read_to_string("/etc/os-release").ok().and_then(|s| {
        s.lines()
            .find_map(|l| l.strip_prefix("PRETTY_NAME="))
            .map(|v| v.trim_matches('"').to_owned())
    });
    serde_json::json!({
        "os": std::env::consts::OS, "architecture": std::env::consts::ARCH,
        "os_release": os_release, "kernel": command("uname", &["-sr"]),
        "load_average_1_5_15_min": load_average,
        "cpu_model": cpu, "logical_processors": std::thread::available_parallelism().map(|n| n.get()).ok(),
        "rustc": command("rustc", &["--version"]), "cargo": command("cargo", &["--version"]),
        "package_version": env!("CARGO_PKG_VERSION"), "clarabel": "0.11.1", "astro_float": "0.9.6",
        "timing_threads": 1, "unix_seconds": std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).ok().map(|d| d.as_secs()),
        "arithmetic": "IEEE 754 binary64 for timed methods; arbitrary precision for references"
    })
}
