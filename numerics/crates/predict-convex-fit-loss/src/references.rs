//! Section 4.2: free-boundary affine patches and the 39 interior dual samples.

use crate::contact::{curvature, target, target_prime, Contact};
use crate::hp::{self, f, int, F};
use crate::io::write_output;
use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};

fn residual(z: &F, center: &F, width: &F, rho: &F, fl: &F, fr: &F) -> F {
    (int(1) - z) * fl / int(2) + (int(1) + z) * fr / int(2) - target(&(center + width * z), rho)
}
fn moments(center: &F, logwidth: &F, rho: &F, n: usize) -> (F, F) {
    let width = logwidth.exp();
    let fl = target(&(center - &width), rho);
    let fr = target(&(center + &width), rho);
    let r = |z: &F| residual(z, center, &width, rho, &fl, &fr);
    let m0 = hp::integrate(&r, &int(-1), &int(1), n);
    let m1 = hp::integrate(|z| z * r(z), &int(-1), &int(1), n);
    (m0, m1)
}

fn solve_row(contact: &Contact, t: &F) -> Result<Value> {
    let rho = &contact.rho - t;
    // Initial curvature roots depend only on the target, not on the asymptotic
    // coefficient or exponent used later for the comparison column.
    let root_tol = f("1e-70");
    let zl = hp::bisect(
        |p| curvature(p, &rho),
        int(10),
        contact.p.clone(),
        &root_tol,
    )?;
    let zr = hp::bisect(
        |p| curvature(p, &rho),
        contact.p.clone(),
        int(75),
        &root_tol,
    )?;
    let initial_center = (&zl + &zr) / int(2);
    let initial_logwidth = (&zr - &zl).ln();
    let (center, lw) = hp::newton2(
        |c, w| moments(c, w, &rho, 64),
        initial_center,
        initial_logwidth,
        &f("1e-68"),
        80,
    )?;
    let width = lw.exp();
    let left = &center - &width;
    let right = &center + &width;
    ensure!(
        left > int(10) && left < zl && right > zr && right < int(75),
        "patch has invalid endpoints"
    );
    let fl = target(&left, &rho);
    let fr = target(&right, &rho);
    let slope = (&fr - &fl) / (&right - &left);
    let r = |z: &F| residual(z, &center, &width, &rho, &fl, &fr);
    let loss64 = &width * hp::integrate(|z| r(z).powi(2), &int(-1), &int(1), 64);
    let loss = &width * hp::integrate(|z| r(z).powi(2), &int(-1), &int(1), 96);
    let quadrature_relative_change = (&loss - &loss64).abs() / &loss;
    ensure!(
        loss > int(0) && quadrature_relative_change < f("1e-60"),
        "reference quadrature did not stabilize"
    );
    let (m0, m1) = moments(&center, &lw, &rho, 96);
    ensure!(
        m0.abs() < f("1e-60") && m1.abs() < f("1e-60"),
        "reference moment check failed"
    );
    let left_jump = &slope - target_prime(&left, &rho);
    let right_jump = target_prime(&right, &rho) - &slope;
    ensure!(
        left_jump > int(0) && right_jump > int(0),
        "reference slope jump check failed"
    );
    let mut samples = Vec::with_capacity(39);
    let mut minimum: Option<F> = None;
    for j in 1..40 {
        let z = int(-1) + int(2 * j) / int(40);
        let potential = width.powi(2) * hp::integrate(|v| (&z - v) * r(v), &int(-1), &z, 64);
        ensure!(
            potential > int(0),
            "interior dual witness is nonpositive at sample {j}"
        );
        if minimum.as_ref().map_or(true, |old| potential < *old) {
            minimum = Some(potential.clone());
        }
        samples.push(json!({"j":j,"z":z.decimal(),"P":(&center+&width*&z).decimal(),"dual":potential.decimal()}));
    }
    let mut outside_min: Option<F> = None;
    for j in 0..=512 {
        let fraction = int(j) / int(512);
        for p in [
            int(10) + (&left - int(10)) * &fraction,
            &right + (int(75) - &right) * &fraction,
        ] {
            let q = curvature(&p, &rho);
            if outside_min.as_ref().map_or(true, |old| q < *old) {
                outside_min = Some(q);
            }
        }
    }
    ensure!(
        outside_min.as_ref().unwrap() > &int(0),
        "outside-patch curvature sample failed"
    );
    let predicted = contact.predict(t);
    Ok(json!({"t":t.decimal(),"rho":rho.decimal(),
        "predicted_integrated_loss":predicted.decimal(),"reference_integrated_loss":loss.decimal(),
        "prediction_relative_percent":(int(100)*(&predicted/&loss-int(1))).decimal(),
        "left":left.decimal(),"right":right.decimal(),"center":center.decimal(),"half_width":width.decimal(),
        "left_slope_jump":left_jump.decimal(),"right_slope_jump":right_jump.decimal(),
        "moment_residuals":[m0.decimal(),m1.decimal()],
        "minimum_sampled_dual":minimum.unwrap().decimal(),"dual_sample_count":samples.len(),"dual_samples":samples,
        "minimum_sampled_outside_curvature":outside_min.unwrap().decimal(),
        "reference_RMSE":(&loss/int(65)).sqrt().decimal(),
        "quadrature_relative_change_64_to_96":quadrature_relative_change.decimal()}))
}

pub fn run() -> Result<()> {
    hp::set_precision(60);
    let contact = Contact::solve()?;
    let budget = int(65) * f("0.01").powi(2);
    let budget_t = contact.inverse(&budget);
    let mut parameters: Vec<F> = ["0.25", "0.5", "1", "2", "4", "8"]
        .iter()
        .map(|s| f(s))
        .collect();
    parameters.push(budget_t.clone());
    let mut rows = Vec::new();
    for t in parameters {
        rows.push(solve_row(&contact, &t).with_context(|| format!("reference at t={t}"))?);
    }
    let mut report = json!({
        "requested_decimal_digits":60,"working_precision_bits":hp::precision_bits(),
        "contact":contact.value(),"domain_MW":[10,75],"rows":rows,
        "demonstration_budget":{"RMSE_dollars":"0.01","integrated_squared_loss":budget.decimal(),
            "predicted_t":budget_t.decimal(),"predicted_rho":(&contact.rho-&budget_t).decimal()},
        "method":"center/log-half-width moment solve; 64-node Gauss-Legendre and 96-node independent quadrature check",
        "status":"computed floating-point affine-patch reference with moment, slope, and sampled dual witnesses",
        "scope":"39 positive interior samples are numerical witnesses; no continuous interval enclosure is claimed"});
    for (key, value) in contact.value().as_object().unwrap() {
        report[key] = value.clone();
    }
    write_output("references", "reference-results", &report)
}
