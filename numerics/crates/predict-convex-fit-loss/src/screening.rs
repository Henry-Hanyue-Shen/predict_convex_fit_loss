//! Section 4.3: budget classification and selective fitting with delta=0.035.
use crate::{
    io,
    model::{Patch, BUDGET},
};
use anyhow::{ensure, Context, Result};
use serde_json::json;

pub fn run() -> Result<()> {
    let data = io::read_output("timing", "timing-queries")?;
    let queries = data.as_array().context("timing queries array")?;
    let mut summaries = Vec::new();
    let mut selective = Vec::new();
    let patch = Patch::new();
    for count in [6, 24, 96] {
        let mut disagreements = Vec::new();
        let mut qp_disagreements = Vec::new();
        let mut errors = Vec::new();
        let (mut law_pass, mut patch_pass, mut deferred, mut selective_agreement) = (0, 0, 0, 0);
        for index in 0..count {
            let get = |method: &str| {
                queries
                    .iter()
                    .find(|r| {
                        r["count"] == count
                            && r["repetition"] == 0
                            && r["index"] == index
                            && r["method"] == method
                    })
                    .context("missing timed query")
            };
            let law = get("law")?;
            let reference = get("patch")?;
            let qp = get("qp")?;
            ensure!(
                reference["success"] == true,
                "patch did not converge, cannot classify query {index}"
            );
            let predicted = io::number(&law["loss"])?;
            let fitted = io::number(&reference["loss"])?;
            let qp_loss = io::number(&qp["loss"])?;
            let t = io::number(&reference["t"])?;
            let rho = io::number(&reference["rho"])?;
            law_pass += usize::from(predicted <= BUDGET);
            patch_pass += usize::from(fitted <= BUDGET);
            errors.push(100.0 * (predicted / fitted - 1.0));
            if (predicted <= BUDGET) != (fitted <= BUDGET) {
                disagreements.push(json!({"index":index,"t":t,"rho":rho,"predicted_loss":predicted,"fitted_loss":fitted,"predicted_pass":predicted<=BUDGET,"fitted_pass":fitted<=BUDGET}));
            }
            if (qp_loss <= BUDGET) != (fitted <= BUDGET) {
                qp_disagreements.push(index);
            }
            let lower = predicted / 1.035;
            let upper = predicted / 0.965;
            let needs_fit = lower <= BUDGET && BUDGET <= upper;
            // Actually fit just the deferred query; the timed fits remain an independent comparison.
            let new_fit = if needs_fit {
                Some(patch.solve(t, rho)?)
            } else {
                None
            };
            if let Some(ref fit) = new_fit {
                ensure!(fit["success"] == true, "selective fit did not converge");
            }
            let pass = match &new_fit {
                Some(fit) => io::number(&fit["loss"])? <= BUDGET,
                None => predicted <= BUDGET,
            };
            deferred += usize::from(needs_fit);
            selective_agreement += usize::from(pass == (fitted <= BUDGET));
            selective.push(json!({"count":count,"index":index,"t":t,"rho":rho,"predicted_loss":predicted,"delta":0.035,
                "interval_lower":lower,"interval_upper":upper,"fit_required":needs_fit,"fit":new_fit,
                "classified_pass":pass,"reference_pass":fitted<=BUDGET,"classification_agrees":pass==(fitted<=BUDGET)}));
        }
        summaries.push(json!({"count":count,"distinct_queries":count,"law_pass_count":law_pass,"patch_pass_count":patch_pass,
            "law_patch_agreement_count":count-disagreements.len(),"law_patch_disagreement_count":disagreements.len(),"disagreements":disagreements,
            "qp_patch_disagreement_count":qp_disagreements.len(),"qp_disagreement_indices":qp_disagreements,
            "law_relative_error_percent_range":[errors.iter().copied().fold(f64::INFINITY,f64::min),errors.iter().copied().fold(f64::NEG_INFINITY,f64::max)],
            "selective_fit_count":deferred,"prediction_only_count":count-deferred,"selective_agreement_count":selective_agreement}));
    }
    io::write_output(
        "screening",
        "summary",
        &json!({"budget":BUDGET,"delta":0.035,"screening":summaries,
        "interpretation":"The delta bound is an empirical screening assumption, not a proven finite-parameter remainder bound."}),
    )?;
    io::write_output("screening", "selective-queries", &json!(selective))
}
