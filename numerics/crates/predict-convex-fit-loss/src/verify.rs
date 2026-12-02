//! Read-only acceptance checks. Expected values never feed the numerical kernels.
use crate::{
    hp::{self, f, int},
    io,
};
use anyhow::{bail, Context, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs};

#[derive(Debug, Deserialize)]
struct Check {
    id: usize,
    section: String,
    quantity: String,
    printed: String,
    scale: String,
    category: String,
    rust_file: String,
    pointer: String,
    #[serde(default)]
    predicate: Option<String>,
    #[serde(default)]
    correction_note: Option<String>,
}

fn decimal_text(v: &Value) -> Result<String> {
    let s = match v {
        Value::String(s) => s.clone(),
        Value::Number(n) => n.to_string(),
        _ => bail!("expected number or decimal string"),
    };
    // Reject malformed data before entering the HP parser, whose inputs are otherwise constants.
    let candidate = s.parse::<f64>().context("invalid decimal output")?;
    anyhow::ensure!(candidate.is_finite(), "nonfinite output");
    Ok(s)
}

/// Return the last printed decimal place, including a scientific exponent.
fn quantum(text: &str) -> Result<String> {
    let lower = text.to_ascii_lowercase();
    let mut parts = lower.split('e');
    let mantissa = parts.next().unwrap();
    let exponent = parts
        .next()
        .map(str::parse::<i32>)
        .transpose()?
        .unwrap_or(0);
    let decimals = mantissa.split_once('.').map(|(_, s)| s.len()).unwrap_or(0) as i32;
    Ok(format!("1e{}", exponent - decimals))
}

fn rounded_match(actual: &str, scale: &str, printed: &str) -> Result<bool> {
    let delta = (f(actual) * f(scale) - f(printed)).abs();
    let half = f(&quantum(printed)?) / int(2);
    // No fixture lies at an exact tie. Test the rounding cell at full precision.
    Ok(delta < half)
}

fn workload_integrity() -> Result<usize> {
    if io::output_root().join("run_all/manifest.json").exists() {
        let manifest = io::read_output("run_all", "manifest")?;
        anyhow::ensure!(
            manifest["all_computations_succeeded"] == true,
            "run_all recorded a failed computation; old output must not conceal it"
        );
        anyhow::ensure!(
            manifest["tasks"].as_array().map(Vec::len) == Some(9),
            "incomplete run manifest"
        );
    }
    let trials = io::read_output("timing", "timing-trials")?;
    let trials = trials.as_array().context("timing trials array")?;
    anyhow::ensure!(trials.len() == 27, "expected 27 timing trials");
    for repetition in 0..3 {
        for count in [6, 24, 96] {
            for (method_index, method) in ["law", "patch", "qp"].iter().enumerate() {
                let matching: Vec<_> = trials
                    .iter()
                    .filter(|r| {
                        r["repetition"] == repetition
                            && r["count"] == count
                            && r["method"] == *method
                    })
                    .collect();
                anyhow::ensure!(matching.len() == 1, "missing or duplicate timing trial");
                let trial = matching[0];
                anyhow::ensure!(
                    trial["order_position"].as_u64()
                        == Some(((method_index + 3 - repetition) % 3) as u64),
                    "timing method order did not rotate"
                );
                for key in [
                    "preparation_seconds",
                    "query_wall_seconds",
                    "total_wall_seconds",
                ] {
                    anyhow::ensure!(io::number(&trial[key])? >= 0.0, "invalid duration");
                }
            }
        }
    }
    let angular = io::read_output("angular", "qp_results")?;
    let fits = angular["results"]
        .as_array()
        .context("angular QP records")?;
    anyhow::ensure!(fits.len() == 70, "expected all 70 angular QP cases");
    for fit in fits {
        let n = fit["n"].as_u64().context("angular node count")? as usize;
        fit["status"].as_str().context("angular status")?;
        fit["historical_status"]
            .as_str()
            .context("angular source status")?;
        let filename = fit["nodes_output"].as_str().context("angular node file")?;
        let nodes = io::read_output(
            "angular",
            filename
                .strip_suffix(".json")
                .context("node JSON extension")?,
        )?;
        for key in [
            "theta",
            "target_nodes",
            "nodes",
            "scaled_correction",
            "lifted_nodes",
        ] {
            anyhow::ensure!(
                nodes[key].as_array().map(Vec::len) == Some(n),
                "angular node array has wrong length"
            );
        }
    }
    let index = io::read_output("dispatch", "record-index")?;
    let records = index.as_array().context("dispatch record index")?;
    anyhow::ensure!(records.len() == 108, "expected 108 dispatch records");
    let mut calls = 0usize;
    for record in records {
        let file = record["file"].as_str().context("dispatch record file")?;
        let data = io::read_output(
            "dispatch",
            file.strip_suffix(".json")
                .context("dispatch JSON extension")?,
        )?;
        let runs = data["runs"].as_array().context("dispatch local calls")?;
        let starts = data["nstarts_per_region"]
            .as_u64()
            .context("dispatch starts")? as usize;
        anyhow::ensure!(
            runs.len() == 3 * starts,
            "dispatch region/start count mismatch"
        );
        calls += runs.len();
    }
    anyhow::ensure!(calls == 3852, "expected 3852 actual local call records");
    for n in [1025, 2049, 4097, 8193] {
        for t in crate::model::TEST_T {
            if n == 8193 && t != 8.0 {
                continue;
            }
            let nodes = io::read_output("qp_refinement", &format!("fit-t{t}-n{n}"))?;
            anyhow::ensure!(
                nodes.as_array().map(Vec::len) == Some(n),
                "interval node file has wrong length"
            );
        }
    }
    for (stem, n) in [("target_curves", 261), ("curvature_zoom_curves", 361)] {
        anyhow::ensure!(
            io::read_output("figure1", stem)?.as_array().map(Vec::len) == Some(n),
            "Figure 1 grid count mismatch"
        );
    }
    // Read every produced JSON/CSV artifact, including diagnostic/node files.
    fn scan(dir: &std::path::Path, count: &mut usize) -> Result<()> {
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                scan(&path, count)?;
                continue;
            }
            match path.extension().and_then(|s| s.to_str()) {
                Some("json") => {
                    let _: Value = serde_json::from_str(&fs::read_to_string(&path)?)?;
                    anyhow::ensure!(
                        path.with_extension("csv").exists(),
                        "JSON output has no companion CSV: {}",
                        path.display()
                    );
                    *count += 1;
                }
                Some("csv") => {
                    let mut reader = csv::Reader::from_path(&path)?;
                    for record in reader.records() {
                        record?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    let mut files = 0;
    scan(&io::output_root(), &mut files)?;
    Ok(files)
}

pub fn run() -> Result<()> {
    hp::set_precision(90);
    let checks: Vec<Check> =
        serde_json::from_str(include_str!("../../../data/NUMBER_CHECKS.json"))?;
    anyhow::ensure!(checks.len() == 134, "expected exactly 134 source checks");
    let mut cache: BTreeMap<String, Value> = BTreeMap::new();
    let mut rows = Vec::new();
    let mut failures = 0usize;
    let mut report=String::from("# Numerical reproduction report\n\nThis report compares newly computed Rust outputs with all 134 source entries. Deterministic values are checked in arbitrary precision against the rounding cell of the printed value. Solver outcomes are reported side by side; elapsed times are measurements from this run. Missing or invalid outputs fail the run.\n\n");
    report.push_str("| ID | Final section | Quantity | Category | Printed | Rust value after scale | Result |\n|---:|---|---|---|---:|---:|---|\n");
    for c in &checks {
        let outcome = (|| -> Result<(String, String)> {
            if !cache.contains_key(&c.rust_file) {
                let path = io::output_root().join(&c.rust_file);
                let data = serde_json::from_str(
                    &fs::read_to_string(&path)
                        .with_context(|| format!("missing {}", c.rust_file))?,
                )?;
                cache.insert(c.rust_file.clone(), data);
            }
            let data = &cache[&c.rust_file];
            let v = data.pointer(&c.pointer).with_context(|| {
                format!("missing JSON pointer {} in {}", c.pointer, c.rust_file)
            })?;
            if c.predicate.as_deref() == Some("true") {
                return Ok((
                    v.to_string(),
                    if v == true { "PASS" } else { "FAIL" }.to_owned(),
                ));
            }
            if c.predicate.as_deref() == Some("all_reference_dual_counts") {
                let all = data["rows"]
                    .as_array()
                    .context("reference rows")?
                    .iter()
                    .all(|r| {
                        r["dual_sample_count"].as_u64() == Some(39)
                            && r["dual_samples"].as_array().map(|a| a.len()) == Some(39)
                    });
                return Ok((v.to_string(), if all { "PASS" } else { "FAIL" }.to_owned()));
            }
            let raw = decimal_text(v)?;
            let scaled = f(&raw) * f(&c.scale);
            let result = match c.category.as_str() {
                "deterministic" => {
                    if rounded_match(&raw, &c.scale, &c.printed)? {
                        "PASS"
                    } else {
                        "FAIL"
                    }
                }
                "solver-dependent" => "REPORTED",
                "timing" => "MEASURED",
                _ => bail!("unknown category"),
            };
            // Preserve decimal strings in JSON; compact display only affects Markdown.
            Ok((scaled.decimal(), result.to_owned()))
        })();
        let (actual, status, error) = match outcome {
            Ok((a, s)) => (a, s, None),
            Err(e) => (
                String::from("—"),
                String::from("FAIL"),
                Some(format!("{e:#}")),
            ),
        };
        if status == "FAIL" {
            failures += 1;
        }
        let compact = if actual == "—" || actual == "true" || actual == "false" {
            actual.clone()
        } else {
            actual
                .parse::<f64>()
                .map(|x| format!("{x:.16e}"))
                .unwrap_or_else(|_| actual.clone())
        };
        report.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} |\n",
            c.id,
            c.section,
            c.quantity.replace('|', "/"),
            c.category,
            c.printed,
            compact,
            status
        ));
        rows.push(json!({"id":c.id,"section":c.section,"quantity":c.quantity,"category":c.category,
            "printed":c.printed,"scale":c.scale,"actual_scaled":actual,"result":status,"error":error,
            "rust_file":c.rust_file,"json_pointer":c.pointer,"correction_note":c.correction_note}));
    }
    report.push_str("\n## Output integrity and camera-ready additions\n\n");
    match workload_integrity() {
        Ok(files)=>report.push_str(&format!("- Read {files} JSON artifacts and their CSV companions; detailed trial, dispatch, QP node, and Figure 1 inventories: **PASS**.\n")),
        Err(error)=>{failures+=1;report.push_str(&format!("- Detailed output inventory: **FAIL**, {error:#}.\n"));},
    }
    // These requirements were added in the final manuscript or describe the full protocol.
    let extras = [
        ("timing/summary.json", "/trials", 27usize, "timing trials"),
        (
            "timing/summary.json",
            "/queries",
            1134,
            "timed query records",
        ),
        (
            "screening/summary.json",
            "/screening/2/law_patch_agreement_count",
            95,
            "96-query prediction agreement",
        ),
        (
            "screening/summary.json",
            "/screening/2/selective_fit_count",
            1,
            "96-query selective fit count",
        ),
        (
            "screening/summary.json",
            "/screening/2/selective_agreement_count",
            96,
            "selective classification agreement",
        ),
    ];
    for (file, pointer, expected, label) in extras {
        let value = cache
            .get(file)
            .and_then(|v| v.pointer(pointer))
            .and_then(Value::as_u64);
        let pass = value == Some(expected as u64);
        if !pass {
            failures += 1;
        }
        report.push_str(&format!(
            "- {}: expected {}, observed {:?}: **{}**.\n",
            label,
            expected,
            value,
            if pass { "PASS" } else { "FAIL" }
        ));
    }
    let timing_integrity = (|| -> Result<()> {
        let data = io::read_output("timing", "timing-queries")?;
        let queries = data.as_array().context("timing query array")?;
        anyhow::ensure!(queries.len() == 1134, "timed query count differs from 1134");
        for repetition in 0..3 {
            for count in [6, 24, 96] {
                for method in ["law", "patch", "qp"] {
                    let batch: Vec<_> = queries
                        .iter()
                        .filter(|r| {
                            r["repetition"] == repetition
                                && r["count"] == count
                                && r["method"] == method
                        })
                        .collect();
                    anyhow::ensure!(batch.len() == count, "missing timing group");
                    for index in 0..count {
                        let matches: Vec<_> =
                            batch.iter().filter(|r| r["index"] == index).collect();
                        anyhow::ensure!(matches.len() == 1, "duplicated/missing timing index");
                        let r = matches[0];
                        io::number(&r["loss"])?;
                        if method == "qp" {
                            anyhow::ensure!(
                                r["post_lift_feasible"] == true,
                                "timed QP is not feasible"
                            );
                        } else {
                            anyhow::ensure!(r["success"] == true, "timed formula or patch failed");
                        }
                    }
                }
            }
        }
        Ok(())
    })();
    if let Err(e) = timing_integrity {
        failures += 1;
        report.push_str(&format!(
            "- Complete timing record integrity: **FAIL**, {e:#}.\n"
        ));
    } else {
        report.push_str("- All 27 timing groups, 1134 unique query records, 378 patch successes, and 378 corrected QP feasibility checks: **PASS**.\n");
    }

    let table3_integrity = (|| -> Result<()> {
        let data = io::read_output("table3", "checks")?;
        let rows = data["table3_rows"]
            .as_array()
            .context("all three Table 3 targets")?;
        anyhow::ensure!(rows.len() == 3, "Table 3 row count");
        let scales = [
            int(3).pow(&f("2.5")) / int(16),
            int(7).pow(&(int(5) / int(6))) / int(64),
            int(10) / int(3) * int(120).pow(&f("0.25")),
        ];
        for i in 0..3 {
            let row = &rows[i];
            let exponent = f(&decimal_text(&row["squared_loss_exponent"])?);
            let expected = [int(9) / int(2), int(17) / int(6), int(13) / int(4)][i].clone();
            anyhow::ensure!(
                (exponent - expected).abs() < f("1e-60"),
                "Table 3 exponent mismatch"
            );
            let scale = f(&decimal_text(&row["squared_loss_scale"])?);
            anyhow::ensure!(
                (&scale - &scales[i]).abs() < f("1e-60"),
                "Table 3 scale mismatch"
            );
            let full = f(&decimal_text(&row["full_leading_coefficient"])?);
            let model = f(&decimal_text(&row["model_E_m2"])?);
            anyhow::ensure!(
                (&full - scale * model).abs() < f("1e-60"),
                "Table 3 full coefficient mismatch"
            );
            if i == 0 {
                anyhow::ensure!(
                    (full - int(80) * int(5).sqrt() / int(567)).abs() < f("1e-60"),
                    "exponential interval coefficient mismatch"
                );
            }
        }
        Ok(())
    })();
    if let Err(e) = table3_integrity {
        failures += 1;
        report.push_str(&format!("- All three actual interval targets and their complete Table 3 laws: **FAIL**, {e:#}.\n"));
    } else {
        report.push_str(
            "- All three actual interval targets and their complete Table 3 laws: **PASS**.\n",
        );
    }
    let historical: Value =
        serde_json::from_str(include_str!("../../../data/QP_STATUS_CHECKS.json"))?;
    report.push_str("\n## QP statuses and feasibility\n\n| Item | t | Nodes | Source status | Rust status | Post-lift feasible |\n|---|---:|---:|---|---|---|\n");
    for name in ["refinement", "refinement-followup"] {
        let result = io::read_output("qp_refinement", name);
        if let Ok(data) = result {
            if let Some(values) = data["results"].as_array() {
                for r in values {
                    let expected = historical
                        .as_array()
                        .unwrap()
                        .iter()
                        .find(|v| v["t"] == r["t"] && v["n"] == r["n"])
                        .map(|v| v["printed_status"].clone())
                        .unwrap_or(Value::Null);
                    report.push_str(&format!(
                        "| {} | {} | {} | {} | {} | {} |\n",
                        name, r["t"], r["n"], expected, r["status"], r["post_lift_feasible"]
                    ));
                    if r["post_lift_feasible"] != true {
                        failures += 1;
                    }
                }
            }
        }
    }
    if let Ok(angular) = io::read_output("angular", "qp_results") {
        report.push_str("\n## Angular QP statuses\n\n| Family | t | Nodes | Source status | Rust status | Accepted current iterate |\n|---|---:|---:|---|---|---|\n");
        if let Some(values) = angular["results"].as_array() {
            for r in values {
                report.push_str(&format!(
                    "| {} | {} | {} | {} | {} | {} |\n",
                    r["family"],
                    r["t"],
                    r["n"],
                    r["historical_status"],
                    r["status"],
                    r["solver_returned_solution"]
                ));
            }
        }
    }
    if let Ok(dispatch) = io::read_output("dispatch", "dispatch-summary") {
        report.push_str(&format!("\nDispatch incumbent unit-1 range: `{}` to `{}` MW. Maximum paired original-objective change: `{}`; maximum paired coordinate change: `{}`. These are the current solver's computed values.\n",
            dispatch["minimum_best_P1"],dispatch["maximum_best_P1"],dispatch["maximum_paired_original_objective_change"],dispatch["maximum_paired_coordinate_change"]));
    }
    let errors: Vec<_> = rows.iter().filter(|r| r["result"] == "FAIL").collect();
    if !errors.is_empty() {
        report.push_str("\n## Failed checks\n\n");
        for r in errors {
            report.push_str(&format!(
                "- ID {}: {}. Output `{}` at `{}`.\n",
                r["id"],
                r["error"]
                    .as_str()
                    .unwrap_or("value does not round to the printed number"),
                r["rust_file"].as_str().unwrap(),
                r["json_pointer"].as_str().unwrap()
            ));
        }
    }
    report.push_str(&format!("\n134 source checks processed; **{failures} failed checks including output-integrity checks**. Rust outputs are never replaced by saved source results.\n"));
    io::write_output(
        "verify",
        "checks",
        &json!({"source_checks":134,"failed_checks":failures,"checks":rows}),
    )?;
    fs::write(io::output_root().join("VERIFY_REPORT.md"), report)?;
    if failures > 0 {
        bail!("{failures} verification checks failed; see output/VERIFY_REPORT.md");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn printed_precision_is_not_a_relative_tolerance() {
        hp::set_precision(60);
        assert!(rounded_match("47.3927425110482547", "1", "47.3927425110").unwrap());
        assert!(!rounded_match("47.39274251106", "1", "47.3927425110").unwrap());
        assert!(rounded_match("0.0001070383747734285946685", "1", "1.070383747734286e-4").unwrap());
        assert!(rounded_match("0.0006519", "1000", "0.652").unwrap());
    }
}
