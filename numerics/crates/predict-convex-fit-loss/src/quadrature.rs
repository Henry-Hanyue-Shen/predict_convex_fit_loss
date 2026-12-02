//! Gauss--Legendre rules with ascending nodes on [-1,1].
pub fn gauss_legendre(n: usize) -> (Vec<f64>, Vec<f64>) {
    assert!(n > 0);
    let mut x = vec![0.0; n];
    let mut w = vec![0.0; n];
    for i in 0..n.div_ceil(2) {
        let mut z = (std::f64::consts::PI * (i as f64 + 0.75) / (n as f64 + 0.5)).cos();
        for _ in 0..100 {
            let (p, dp) = legendre(n, z);
            let next = z - p / dp;
            if (next - z).abs() <= 2.0 * f64::EPSILON {
                z = next;
                break;
            }
            z = next;
        }
        let (_, dp) = legendre(n, z);
        let weight = 2.0 / ((1.0 - z * z) * dp * dp);
        x[i] = -z;
        x[n - 1 - i] = z;
        w[i] = weight;
        w[n - 1 - i] = weight;
    }
    (x, w)
}

fn legendre(n: usize, x: f64) -> (f64, f64) {
    let (mut p0, mut p1) = (1.0, x);
    if n == 1 {
        return (x, 1.0);
    }
    for k in 2..=n {
        let p = ((2 * k - 1) as f64 * x * p1 - (k - 1) as f64 * p0) / k as f64;
        p0 = p1;
        p1 = p;
    }
    (p1, n as f64 * (x * p1 - p0) / (x * x - 1.0))
}

pub fn integrate<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    let (x, w) = gauss_legendre(n);
    let half = (b - a) / 2.0;
    let center = (a + b) / 2.0;
    half * x
        .iter()
        .zip(w)
        .map(|(x, w)| w * f(center + half * x))
        .sum::<f64>()
}

pub fn geomspace(a: f64, b: f64, n: usize) -> Vec<f64> {
    assert!(a > 0.0 && b > 0.0 && n >= 2);
    // NumPy geomspace uses log10-space and restores the two endpoints.
    let lo = a.log10();
    let step = (b.log10() - lo) / (n - 1) as f64;
    let mut values: Vec<f64> = (0..n).map(|i| 10_f64.powf(lo + i as f64 * step)).collect();
    values[0] = a;
    values[n - 1] = b;
    values
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn integrates_polynomials_and_preserves_symmetry() {
        for n in [16, 32, 64] {
            let (x, w) = gauss_legendre(n);
            assert!((w.iter().sum::<f64>() - 2.0).abs() < 5e-14);
            for k in [0, 2, 4, 12, 24] {
                let s = x.iter().zip(&w).map(|(x, w)| w * x.powi(k)).sum::<f64>();
                assert!((s - 2.0 / (k + 1) as f64).abs() < 5e-14);
            }
        }
    }
}
