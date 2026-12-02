//! Run the complete paper workload, retaining failures and always writing verification.
use anyhow::{bail, Result};
fn main() -> Result<()> {
    let tasks: [(&str, fn() -> Result<()>); 9] = [
        ("contact", predict_convex_fit_loss::contact::run),
        ("references", predict_convex_fit_loss::references::run),
        ("qp_refinement", predict_convex_fit_loss::qp_refinement::run),
        ("timing", predict_convex_fit_loss::timing::run),
        ("screening", predict_convex_fit_loss::screening::run),
        ("dispatch", predict_convex_fit_loss::dispatch::run),
        ("table3", predict_convex_fit_loss::table3::run),
        ("angular", predict_convex_fit_loss::angular::run),
        ("figure1", predict_convex_fit_loss::figure1::run),
    ];
    let mut failed = Vec::new();
    let mut records = Vec::new();
    let began = std::time::Instant::now();
    for (name, run) in tasks {
        eprintln!("=== {name} ===");
        let start = std::time::Instant::now();
        match run() {
            Ok(())=>records.push(serde_json::json!({"item":name,"success":true,"seconds":start.elapsed().as_secs_f64()})),
            Err(error)=>{
                eprintln!("{name} failed: {error:#}");failed.push(name);
                records.push(serde_json::json!({"item":name,"success":false,"seconds":start.elapsed().as_secs_f64(),"error":format!("{error:#}")}));
            },
        }
    }
    predict_convex_fit_loss::io::write_output(
        "run_all",
        "manifest",
        &serde_json::json!({"tasks":records,"computation_seconds":began.elapsed().as_secs_f64(),
        "all_computations_succeeded":failed.is_empty(),"machine":predict_convex_fit_loss::io::machine()}),
    )?;
    if let Err(error) = predict_convex_fit_loss::verify::run() {
        eprintln!("verify failed: {error:#}");
        failed.push("verify");
    }
    if !failed.is_empty() {
        bail!("failed items: {}", failed.join(", "));
    }
    Ok(())
}
