//! Section 4.3 / Table 2: sequential warm timings with rotated method order.
use crate::{
    io,
    model::{self, Patch},
    qp::Grid,
    quadrature::geomspace,
};
use anyhow::{ensure, Result};
use serde_json::{json, Value};
use std::{collections::BTreeMap, time::Instant};

fn statuses(rows: &[Value]) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for r in rows {
        let s = r["status"]
            .as_str()
            .map(str::to_owned)
            .unwrap_or_else(|| r["status"].to_string());
        *out.entry(s).or_insert(0) += 1;
    }
    out
}
fn distribution(mut values: Vec<f64>) -> Value {
    values.sort_by(f64::total_cmp);
    let n = values.len();
    let median = if n % 2 == 1 {
        values[n / 2]
    } else {
        (values[n / 2 - 1] + values[n / 2]) / 2.0
    };
    json!({"median":median,"minimum":values[0],"maximum":values[n-1]})
}

pub fn run() -> Result<()> {
    for key in [
        "OPENBLAS_NUM_THREADS",
        "OMP_NUM_THREADS",
        "MKL_NUM_THREADS",
        "NUMEXPR_NUM_THREADS",
    ] {
        std::env::set_var(key, "1");
    }
    io::write_output("timing", "machine", &io::machine())?;
    let critical = model::critical()?;
    io::write_output(
        "timing",
        "fresh-critical",
        &serde_json::to_value(&critical)?,
    )?;
    // The Python run uses the immutable high-precision threshold to make query inputs.
    let references = io::read_output("references", "reference-results")?;
    let rho_star = io::number(&references["rho_star"])?;
    model::critical()?;
    model::critical()?;
    Grid::new(4097).solve(1.0, critical.rho_star - 1.0)?;
    Patch::new().solve(1.0, critical.rho_star - 1.0)?;
    let mut trials = Vec::new();
    let mut queries = Vec::new();
    let methods = ["law", "patch", "qp"];
    for repetition in 0..3 {
        for count in [6, 24, 96] {
            let ts = geomspace(0.25, 8.0, count);
            for rotation in 0..3 {
                let method = methods[(rotation + repetition) % 3];
                eprintln!(
                    "timing repetition={}, queries={count}, method={method}",
                    repetition + 1
                );
                let start = Instant::now();
                let law = if method == "law" {
                    Some(model::critical()?)
                } else {
                    None
                };
                let patch = if method == "patch" {
                    Some(Patch::new())
                } else {
                    None
                };
                let grid = if method == "qp" {
                    Some(Grid::new(4097))
                } else {
                    None
                };
                let ready = Instant::now();
                let mut records = Vec::with_capacity(count);
                let mut checksum = 0.0;
                for (index, &t) in ts.iter().enumerate() {
                    let rho = rho_star - t;
                    let mut result = match method {
                        "law" => {
                            let begin = Instant::now();
                            let c = law.as_ref().unwrap();
                            let loss = std::hint::black_box(c.k * (c.rho_star - rho).powf(4.5));
                            let elapsed = begin.elapsed().as_secs_f64();
                            json!({"t":t,"rho":rho,"loss":loss,"status":"formula","success":c.success,"total_seconds":elapsed})
                        }
                        "patch" => patch.as_ref().unwrap().solve(t, rho)?,
                        _ => grid.as_ref().unwrap().solve(t, rho)?.result,
                    };
                    checksum += io::number(&result["loss"])?;
                    result["method"] = json!(method);
                    result["repetition"] = json!(repetition);
                    result["count"] = json!(count);
                    result["index"] = json!(index);
                    records.push(result);
                }
                let done = Instant::now();
                let mut trial = json!({"method":method,"repetition":repetition,"count":count,"order_position":rotation,
                    "preparation_seconds":(ready-start).as_secs_f64(),"query_wall_seconds":(done-ready).as_secs_f64(),
                    "total_wall_seconds":(done-start).as_secs_f64(),
                    "sum_query_seconds":records.iter().map(|r|r["total_seconds"].as_f64().unwrap()).sum::<f64>(),
                    "status_counts":statuses(&records),"output_checksum":checksum,"critical":law});
                if method == "qp" {
                    trial["all_post_lift_feasible"] =
                        json!(records.iter().all(|r| r["post_lift_feasible"] == true));
                }
                trials.push(trial);
                queries.extend(records);
                // Serialization and progress reporting are outside all measured intervals.
                io::write_output("timing", "timing-trials", &json!(trials))?;
                io::write_output("timing", "timing-queries", &json!(queries))?;
            }
        }
    }
    ensure!(
        trials.len() == 27 && queries.len() == 1134,
        "timing protocol count mismatch"
    );
    let mut summary = Vec::new();
    for count in [6, 24, 96] {
        for method in methods {
            let batch: Vec<_> = trials
                .iter()
                .filter(|r| r["count"] == count && r["method"] == method)
                .collect();
            let records: Vec<Value> = queries
                .iter()
                .filter(|r| r["count"] == count && r["method"] == method)
                .cloned()
                .collect();
            let mut s = json!({"method":method,"count":count,"runs":batch.len(),"status_counts":statuses(&records)});
            for key in [
                "preparation_seconds",
                "query_wall_seconds",
                "total_wall_seconds",
                "sum_query_seconds",
            ] {
                s[key] = distribution(batch.iter().map(|r| r[key].as_f64().unwrap()).collect());
            }
            if method == "qp" {
                s["all_post_lift_feasible"] =
                    json!(records.iter().all(|r| r["post_lift_feasible"] == true));
                let mut stages = serde_json::Map::new();
                for key in [
                    "assembly_seconds",
                    "setup_seconds",
                    "solve_seconds",
                    "postfit_seconds",
                ] {
                    stages.insert(
                        key.to_owned(),
                        distribution(records.iter().map(|r| r[key].as_f64().unwrap()).collect())
                            ["median"]
                            .clone(),
                    );
                }
                s["stage_median_query_seconds"] = json!(stages);
            }
            summary.push(s);
        }
    }
    let qp_queries: Vec<_> = queries
        .iter()
        .filter(|r| r["method"] == "qp")
        .cloned()
        .collect();
    let mut qp_statuses = statuses(&qp_queries);
    for name in ["Solved", "AlmostSolved"] {
        qp_statuses.entry(name.to_owned()).or_insert(0);
    }
    io::write_output(
        "timing",
        "summary",
        &json!({"timing":summary,"qp_status_counts":qp_statuses,"qp_query_count":qp_queries.len(),
        "trials":trials.len(),"queries":queries.len(),"single_threaded":true,"interval_qp_tolerance":crate::qp::interval_tolerance()}),
    )
}
