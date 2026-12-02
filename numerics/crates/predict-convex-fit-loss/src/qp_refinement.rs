//! Section 4.2 / Table 1, including the unresolved finest-grid follow-up.
use crate::{
    io,
    model::{self, Patch},
    qp::Grid,
};
use anyhow::{Context, Result};
use serde_json::{json, Value};

pub fn run() -> Result<()> {
    let references = io::read_output("references", "reference-results")?;
    let rows = references["rows"].as_array().context("reference rows")?;
    let mut results = Vec::new();
    for n in [1025, 2049, 4097, 8193] {
        let mut grid = Grid::new(n);
        grid.add_rule(64);
        for row in rows {
            let t = io::number(&row["t"])?;
            if !model::TEST_T.contains(&t) || (n == 8193 && t != 8.0) {
                continue;
            }
            let rho = io::number(&row["rho"])?;
            let reference = io::number(&row["reference_integrated_loss"])?;
            let mut fit = grid.solve(t, rho)?;
            let loss = io::number(&fit.result["loss"])?;
            fit.result["reference_loss"] = json!(reference);
            fit.result["reference_difference_percent"] = json!(100.0 * (loss / reference - 1.0));
            let high = grid.loss(&fit.h, rho, 64);
            fit.result["loss_64_point_check"] = json!(high);
            fit.result["quadrature_relative_difference"] = json!(high / loss - 1.0);
            let nodes: Vec<_> = (0..n)
                .map(|i| json!({"x":grid.x[i],"raw_h":fit.raw_h[i],"h":fit.h[i],"z":fit.z[i]}))
                .collect();
            io::write_output("qp_refinement", &format!("fit-t{t}-n{n}"), &json!(nodes))?;
            eprintln!(
                "QP t={t}, n={n}, status={}, relative difference={} %",
                fit.result["status"], fit.result["reference_difference_percent"]
            );
            if n == 8193 {
                io::write_output(
                    "qp_refinement",
                    "refinement-followup",
                    &json!({"results":[fit.result]}),
                )?;
            } else {
                results.push(fit.result);
                io::write_output("qp_refinement", "refinement", &json!({"results":results}))?;
            }
        }
    }
    let patch = Patch::new();
    let mut validation = Vec::new();
    for row in rows {
        let t = io::number(&row["t"])?;
        if !model::TEST_T.contains(&t) {
            continue;
        }
        let mut fit = patch.solve(t, io::number(&row["rho"])?)?;
        let reference = io::number(&row["reference_integrated_loss"])?;
        fit["reference_loss"] = json!(reference);
        fit["reference_difference_percent"] =
            json!(100.0 * (io::number(&fit["loss"])? / reference - 1.0));
        validation.push(fit);
    }
    let maximum = validation
        .iter()
        .map(|v| v["reference_difference_percent"].as_f64().unwrap().abs() / 100.0)
        .fold(0.0, f64::max);
    io::write_output(
        "qp_refinement",
        "patch-validation",
        &json!({"results":validation,"maximum_absolute_relative_difference":maximum}),
    )?;
    let table:Vec<Value>=(0..6).map(|i| {
        let t=model::TEST_T[i];
        json!({"t":t,"grids":results.iter().filter(|r|r["t"].as_f64()==Some(t)).cloned().collect::<Vec<_>>()})
    }).collect();
    io::write_output("qp_refinement", "table1", &json!(table))
}
