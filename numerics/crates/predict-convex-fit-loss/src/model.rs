//! Li et al. (2018), Appendix A.2, unit 1; Sections 4.1--4.3 and Figure 1.
use crate::{quadrature::gauss_legendre, roots};
use anyhow::{ensure, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::time::Instant;

pub const TEST_T: [f64; 6] = [0.25, 0.5, 1.0, 2.0, 4.0, 8.0];
pub const BUDGET: f64 = 0.0065;
pub fn cost(x: f64) -> f64 {
    25.0 + 2.0 * x + 0.008 * x * x + 100.0 * (0.042 * (x - 10.0)).sin()
}
pub fn emission(x: f64) -> f64 {
    0.0004091 - 0.0005554 * x + 0.000649 * x * x + 0.0002 * (0.02857 * x).exp()
}
pub fn target(x: f64, rho: f64) -> f64 {
    cost(x) + rho * emission(x)
}
pub fn derivative(x: f64, rho: f64) -> f64 {
    2.0 + 0.016 * x
        + 4.2 * (0.042 * (x - 10.0)).cos()
        + rho * (-0.0005554 + 0.001298 * x + 0.0002 * 0.02857 * (0.02857 * x).exp())
}
pub fn q(x: f64, rho: f64) -> f64 {
    0.016 - 0.1764 * (0.042 * (x - 10.0)).sin() + rho * e2(x)
}
pub fn e2(x: f64) -> f64 {
    0.001298 + 0.0002 * 0.02857_f64.powi(2) * (0.02857 * x).exp()
}
pub fn qx(x: f64, rho: f64) -> f64 {
    -100.0 * 0.042_f64.powi(3) * (0.042 * (x - 10.0)).cos()
        + rho * 0.0002 * 0.02857_f64.powi(3) * (0.02857 * x).exp()
}
pub fn qxx(x: f64, rho: f64) -> f64 {
    100.0 * 0.042_f64.powi(4) * (0.042 * (x - 10.0)).sin()
        + rho * 0.0002 * 0.02857_f64.powi(4) * (0.02857 * x).exp()
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Critical {
    #[serde(rename = "P_star")]
    pub p_star: f64,
    pub rho_star: f64,
    pub kappa: f64,
    pub lambda_: f64,
    #[serde(rename = "K")]
    pub k: f64,
    pub success: bool,
    pub residual: [f64; 2],
    pub nfev: usize,
    pub bracket: [f64; 2],
}
pub fn critical() -> Result<Critical> {
    let rho_at = |x: f64| (0.1764 * (0.042 * (x - 10.0)).sin() - 0.016) / e2(x);
    let root = roots::brent(|x| qx(x, rho_at(x)), 10.0, 75.0, 1e-12)?;
    let p_star = root.x;
    let rho_star = rho_at(p_star);
    let kappa = e2(p_star);
    let lambda_ = qxx(p_star, rho_star) / 2.0;
    let k = 80.0 * 5.0_f64.sqrt() / 567.0 * kappa.powf(4.5) / lambda_.powf(2.5);
    Ok(Critical {
        p_star,
        rho_star,
        kappa,
        lambda_,
        k,
        success: true,
        residual: [q(p_star, rho_star), qx(p_star, rho_star)],
        nfev: root.calls,
        bracket: [10.0, 75.0],
    })
}

pub fn chord_residual(center: f64, width: f64, z: f64, rho: f64) -> f64 {
    let a = 0.042 * (center - 10.0);
    let b = 0.042 * width;
    let d = 0.02857 * width;
    (0.008 + rho * 0.000649) * width * width * (1.0 - z * z)
        + 100.0 * (a.sin() * (b.cos() - (b * z).cos()) + a.cos() * (z * b.sin() - (b * z).sin()))
        + rho * 0.0002 * (0.02857 * center).exp() * (d.cosh() + z * d.sinh() - (d * z).exp())
}

pub struct Patch {
    z: Vec<f64>,
    w: Vec<f64>,
    z64: Vec<f64>,
    w64: Vec<f64>,
}
impl Default for Patch {
    fn default() -> Self {
        Self::new()
    }
}
impl Patch {
    pub fn new() -> Self {
        let (z, w) = gauss_legendre(32);
        let (z64, w64) = gauss_legendre(64);
        Self { z, w, z64, w64 }
    }
    pub fn solve(&self, t: f64, rho: f64) -> Result<Value> {
        ensure!(t > 0.0, "patch requires positive displacement");
        let start = Instant::now();
        let middle = roots::brent(|x| qx(x, rho), 10.0, 75.0, 1e-12)?.x;
        let zl = roots::brent(|x| q(x, rho), 10.0, middle, 1e-12)?.x;
        let zr = roots::brent(|x| q(x, rho), middle, 75.0, 1e-12)?.x;
        let initialized = Instant::now();
        let moments = |v: [f64; 2]| {
            let width = v[1].exp();
            let mut m = [0.0; 2];
            for (&z, &w) in self.z.iter().zip(&self.w) {
                let r = chord_residual(v[0], width, z, rho);
                m[0] += r * w;
                m[1] += z * r * w;
            }
            [m[0] / (t * t), m[1] / (t * t)]
        };
        let fit = roots::newton2(moments, [(zl + zr) / 2.0, (zr - zl).ln()], 1e-9)?;
        let solved = Instant::now();
        let center = fit.x[0];
        let width = fit.x[1].exp();
        let loss = width
            * self
                .z64
                .iter()
                .zip(&self.w64)
                .map(|(&z, &w)| w * chord_residual(center, width, z, rho).powi(2))
                .sum::<f64>();
        let final_moments = moments(fit.x);
        let end = Instant::now();
        ensure!(loss.is_finite(), "nonfinite patch loss");
        let left = center - width;
        let right = center + width;
        ensure!(
            left >= 10.0 && right <= 75.0 && width > 0.0,
            "patch leaves physical domain"
        );
        Ok(
            json!({"t":t,"rho":rho,"loss":loss,"left":left,"right":right,
          "status":if fit.success {1} else {0},"success":fit.success,"nfev":fit.calls,"iterations":fit.iterations,
          "method":"damped Newton, two moment equations", "moment_residuals":[final_moments[0]*t*t,final_moments[1]*t*t],
          "initial_curvature_roots":[zl,zr],"initialization_seconds":(initialized-start).as_secs_f64(),
          "solve_seconds":(solved-initialized).as_secs_f64(),"postfit_seconds":(end-solved).as_secs_f64(),"total_seconds":(end-start).as_secs_f64()}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn binary64_reference_patch_covers_all_six_parameters() {
        let c = critical().unwrap();
        assert!((c.p_star - 47.39274251104825).abs() < 1e-10);
        assert!((c.rho_star - 123.5145606639661).abs() < 1e-10);
        let expected = [
            2.0927827187119716e-7,
            4.740390999673382e-6,
            1.0748814895954416e-4,
            2.442439834520142e-3,
            5.573621144013438e-2,
            1.2829787535612714,
        ];
        let patch = Patch::new();
        for (&t, &reference) in TEST_T.iter().zip(&expected) {
            let fit = patch.solve(t, c.rho_star - t).unwrap();
            assert_eq!(fit["success"], true);
            assert!((fit["loss"].as_f64().unwrap() / reference - 1.0).abs() < 2e-9);
            let left = fit["left"].as_f64().unwrap();
            let right = fit["right"].as_f64().unwrap();
            let rho = c.rho_star - t;
            let slope = (target(right, rho) - target(left, rho)) / (right - left);
            assert!(slope - derivative(left, rho) > 0.0);
            assert!(derivative(right, rho) - slope > 0.0);
        }
    }
}
