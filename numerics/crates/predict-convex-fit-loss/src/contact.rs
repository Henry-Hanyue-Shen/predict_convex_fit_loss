//! Section 4.1: contact point, local loss coefficient, and inverse prediction.

use crate::hp::{self, f, int, F};
use crate::io::write_output;
use anyhow::{ensure, Result};
use serde_json::{json, Value};

/// Published cost/emission model; decimal constants are never promoted from f64.
pub fn target(p: &F, rho: &F) -> F {
    let cost = int(25)
        + int(2) * p
        + f("0.008") * p.powi(2)
        + int(100) * (f("0.042") * (p - int(10))).sin();
    let emission = f("0.0004091") - f("0.0005554") * p
        + f("0.000649") * p.powi(2)
        + f("0.0002") * (f("0.02857") * p).exp();
    cost + rho * emission
}
pub fn target_prime(p: &F, rho: &F) -> F {
    int(2)
        + f("0.016") * p
        + f("4.2") * (f("0.042") * (p - int(10))).cos()
        + rho
            * (-f("0.0005554")
                + f("0.001298") * p
                + f("0.0002") * f("0.02857") * (f("0.02857") * p).exp())
}

/// A=C'', B=E'', followed by their first and second derivatives.
pub fn parts(p: &F) -> (F, F, F, F, F, F) {
    let a = f("0.042");
    let b = f("0.02857");
    let c = f("0.0002");
    let angle = &a * (p - int(10));
    let s = angle.sin();
    let co = angle.cos();
    let e = (&b * p).exp();
    (
        f("0.016") - int(100) * a.powi(2) * &s,
        -int(100) * a.powi(3) * co,
        int(100) * a.powi(4) * s,
        f("0.001298") + &c * b.powi(2) * &e,
        &c * b.powi(3) * &e,
        c * b.powi(4) * e,
    )
}
pub fn curvature(p: &F, rho: &F) -> F {
    let (a, _, _, b, _, _) = parts(p);
    a + rho * b
}

#[derive(Clone, Debug)]
pub struct Contact {
    pub p: F,
    pub rho: F,
    pub kappa: F,
    pub lambda: F,
    pub k: F,
}

impl Contact {
    /// Solve the eliminated stationarity equation A'B-AB'=0 using its exact
    /// analytic derivative A''B-AB'', as in the source arithmetic check.
    pub fn solve() -> Result<Self> {
        let mut p = f("47.4");
        for _ in 0..16 {
            let (a, ap, app, b, bp, bpp) = parts(&p);
            let step = (&ap * &b - &a * &bp) / (&app * &b - &a * &bpp);
            ensure!(step.is_finite(), "contact Newton step is nonfinite");
            p = p - step;
        }
        let (a, ap, app, b, bp, bpp) = parts(&p);
        let rho = -&a / &b;
        let kappa = b.clone();
        let lambda = (app + &rho * bpp) / int(2);
        let k = int(80) * int(5).sqrt() / int(567) * kappa.powi(4) * kappa.sqrt()
            / (lambda.powi(2) * lambda.sqrt());
        let tol = f(&format!("1e-{}", hp::precision() - 4));
        ensure!(
            (&a + &rho * &b).abs() < tol && (&ap + &rho * &bp).abs() < tol,
            "contact equations did not converge"
        );
        ensure!(
            p > int(10) && p < int(75) && kappa > int(0) && lambda > int(0),
            "invalid contact data"
        );
        Ok(Self {
            p,
            rho,
            kappa,
            lambda,
            k,
        })
    }
    pub fn predict(&self, t: &F) -> F {
        &self.k * t.powi(4) * t.sqrt()
    }
    pub fn inverse(&self, loss: &F) -> F {
        (loss / &self.k).pow(&(int(2) / int(9)))
    }
    pub fn value(&self) -> Value {
        let (a, ap, _, b, bp, _) = parts(&self.p);
        json!({"P_star":self.p.decimal(),"rho_star":self.rho.decimal(),
            "kappa":self.kappa.decimal(),"lambda":self.lambda.decimal(),"lambda_":self.lambda.decimal(),"K":self.k.decimal(),
            "q_residual":(a+&self.rho*b).decimal(),"q_P_residual":(ap+&self.rho*bp).decimal(),
            "q_10":curvature(&int(10),&self.rho).decimal(),"q_75":curvature(&int(75),&self.rho).decimal()})
    }
}

pub fn run() -> Result<()> {
    hp::set_precision(80);
    let contact = Contact::solve()?;
    let mut report = contact.value();
    report["requested_decimal_digits"] = json!(80);
    report["working_precision_bits"] = json!(hp::precision_bits());
    report["newton_iterations"] = json!(16);
    report["domain_MW"] = json!([10, 75]);
    report["method"] = json!("Analytic derivatives and arbitrary-precision Newton iteration");
    write_output("contact", "contact", &report)?;

    let budget = int(65) * f("0.01").powi(2);
    let t_budget = contact.inverse(&budget);
    let mut rows = Vec::new();
    for ts in ["0.25", "0.5", "1", "2", "4", "8"] {
        let t = f(ts);
        rows.push(json!({"t":t.decimal(),"rho":(&contact.rho-&t).decimal(),
            "predicted_integrated_loss":contact.predict(&t).decimal()}));
    }
    rows.push(json!({"t":t_budget.decimal(),"rho":(&contact.rho-&t_budget).decimal(),
        "predicted_integrated_loss":contact.predict(&t_budget).decimal(),"demonstration_budget_row":true}));
    let mut predictions = contact.value();
    predictions["rows"] = json!(rows);
    predictions["loss"] = json!("integral_10^75 (h(P)-[C(P)+rho E(P)])^2 dP");
    predictions["fitting_class"] = json!("all continuous convex functions");
    predictions["status"] = json!("predictions obtained from contact data before reference fits");
    write_output("contact", "predictions-before-fitting", &predictions)?;
    write_output(
        "contact",
        "inverse",
        &json!({
        "rmse_budget":"0.01","rmse_budget_to_integral":budget.decimal(),
        "t_pred_at_budget":t_budget.decimal(),"rho_pred_at_budget":(&contact.rho-&t_budget).decimal(),
        "forward_residual":(contact.predict(&t_budget)-budget).decimal(),
        "formula":"t=(integrated_loss/K)^(2/9)",
        "scope":"analyst-chosen demonstration tolerance"}),
    )?;
    Ok(())
}
