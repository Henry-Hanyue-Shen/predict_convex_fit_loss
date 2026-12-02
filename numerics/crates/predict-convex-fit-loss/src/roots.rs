//! Bracketed Brent root finding and a two-variable damped Newton iteration.
use anyhow::{bail, ensure, Result};

#[derive(Debug, Clone)]
pub struct ScalarRoot {
    pub x: f64,
    pub calls: usize,
}

pub fn brent<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, xtol: f64) -> Result<ScalarRoot> {
    let (mut fa, mut fb) = (f(a), f(b));
    let mut calls = 2;
    ensure!(
        fa.is_finite() && fb.is_finite() && fa * fb <= 0.0,
        "root is not bracketed [{a},{b}]"
    );
    if fa == 0.0 {
        return Ok(ScalarRoot { x: a, calls });
    }
    if fb == 0.0 {
        return Ok(ScalarRoot { x: b, calls });
    }
    let (mut c, mut fc) = (a, fa);
    let mut d = b - a;
    let mut e = d;
    for _ in 0..150 {
        if fb.signum() == fc.signum() {
            c = a;
            fc = fa;
            d = b - a;
            e = d;
        }
        if fc.abs() < fb.abs() {
            a = b;
            b = c;
            c = a;
            fa = fb;
            fb = fc;
            fc = fa;
        }
        let tol = 0.5 * xtol + 2.0 * f64::EPSILON * b.abs();
        let m = 0.5 * (c - b);
        if m.abs() <= tol || fb == 0.0 {
            return Ok(ScalarRoot { x: b, calls });
        }
        if e.abs() >= tol && fa.abs() > fb.abs() {
            let s = fb / fa;
            let (mut p, mut q) = if a == c {
                (2.0 * m * s, 1.0 - s)
            } else {
                let q = fa / fc;
                let r = fb / fc;
                (
                    s * (2.0 * m * q * (q - r) - (b - a) * (r - 1.0)),
                    (q - 1.0) * (r - 1.0) * (s - 1.0),
                )
            };
            if p > 0.0 {
                q = -q;
            } else {
                p = -p;
            }
            let old_e = e;
            e = d;
            if 2.0 * p < (3.0 * m * q - (tol * q).abs()).min((old_e * q).abs()) {
                d = p / q;
            } else {
                d = m;
                e = m;
            }
        } else {
            d = m;
            e = m;
        }
        a = b;
        fa = fb;
        b += if d.abs() > tol { d } else { tol.copysign(m) };
        fb = f(b);
        calls += 1;
        ensure!(fb.is_finite(), "nonfinite root residual");
    }
    bail!("Brent iteration limit")
}

#[derive(Debug, Clone)]
pub struct Root2 {
    pub x: [f64; 2],
    pub residual: [f64; 2],
    pub calls: usize,
    pub iterations: usize,
    pub success: bool,
}

/// Same moment equations and 1e-9 step tolerance as the Python patch baseline.
/// Uses a small, explicit damped Newton method; see BUILD_NOTES for MINPACK differences.
pub fn newton2<F: Fn([f64; 2]) -> [f64; 2]>(f: F, mut x: [f64; 2], xtol: f64) -> Result<Root2> {
    let mut fx = f(x);
    let mut calls = 1;
    for iteration in 0..100 {
        ensure!(
            fx.iter().all(|v| v.is_finite()),
            "nonfinite two-variable residual"
        );
        let norm = fx[0].hypot(fx[1]);
        if norm < 1e-12 {
            return Ok(Root2 {
                x,
                residual: fx,
                calls,
                iterations: iteration,
                success: true,
            });
        }
        let mut j = [[0.0; 2]; 2];
        for col in 0..2 {
            let h = 1e-5 * x[col].abs().max(1.0);
            let mut xp = x;
            let mut xm = x;
            xp[col] += h;
            xm[col] -= h;
            let fp = f(xp);
            let fm = f(xm);
            calls += 2;
            for row in 0..2 {
                j[row][col] = (fp[row] - fm[row]) / (2.0 * h);
            }
        }
        let det = j[0][0] * j[1][1] - j[0][1] * j[1][0];
        ensure!(
            det.is_finite() && det.abs() > 1e-30,
            "singular moment Jacobian"
        );
        let step = [
            (-fx[0] * j[1][1] + fx[1] * j[0][1]) / det,
            (-fx[1] * j[0][0] + fx[0] * j[1][0]) / det,
        ];
        let mut factor = 1.0;
        let mut accepted = false;
        for _ in 0..24 {
            let candidate = [x[0] + factor * step[0], x[1] + factor * step[1]];
            let residual = f(candidate);
            calls += 1;
            if residual[0].hypot(residual[1]) < norm {
                let small = (factor * step[0]).abs() <= xtol * x[0].abs().max(1.0)
                    && (factor * step[1]).abs() <= xtol * x[1].abs().max(1.0);
                x = candidate;
                fx = residual;
                accepted = true;
                if small && fx[0].hypot(fx[1]) < 1e-9 {
                    return Ok(Root2 {
                        x,
                        residual: fx,
                        calls,
                        iterations: iteration + 1,
                        success: true,
                    });
                }
                break;
            }
            factor *= 0.5;
        }
        if !accepted {
            return Ok(Root2 {
                x,
                residual: fx,
                calls,
                iterations: iteration + 1,
                success: norm < 1e-9,
            });
        }
    }
    Ok(Root2 {
        x,
        residual: fx,
        calls,
        iterations: 100,
        success: false,
    })
}
