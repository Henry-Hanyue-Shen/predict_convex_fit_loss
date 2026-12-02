//! Li et al. (2018), Appendix A.2, seven units in nine coordinates.
//! The ordinary-power/CHP loss cross block occurs once in published Eq. (6).
pub type Point = [f64; 9];
pub const LO: Point = [10., 20., 30., 40., 81., 40., 0., 0., 0.];
pub const HI: Point = [75., 125., 175., 250., 247., 125.8, 180., 135.6, 2695.2];
// H7 <= 150 is implied by the unchanged heat balance and nonnegative H5,H6.
pub const SCALE: Point = [65., 105., 145., 210., 166., 85.8, 180., 135.6, 150.];
pub const NAMES: [&str; 9] = ["P1", "P2", "P3", "P4", "P5", "P6", "H5", "H6", "H7"];
pub const WITNESS: Point = [69.7, 86.6, 101., 123.7, 183.1, 42., 0.7, 76.3, 73.];
pub const V5: [[f64; 2]; 4] = [[0., 247.], [180., 215.], [104.8, 81.], [0., 98.8]];
pub const V6: [[f64; 2]; 6] = [
    [0., 125.8],
    [32.4, 125.8],
    [135.6, 110.2],
    [75., 40.],
    [15.9, 44.],
    [0., 44.],
];
const A: [f64; 4] = [25., 60., 100., 120.];
const B: [f64; 4] = [2., 1.8, 2.1, 2.];
const D: [f64; 4] = [0.008, 0.003, 0.0012, 0.001];
const AMP: [f64; 4] = [100., 140., 160., 180.];
const FREQ: [f64; 4] = [0.042, 0.04, 0.038, 0.037];
const MU: [f64; 4] = [4.091, 2.543, 4.285, 5.326];
const KAPPA: [f64; 4] = [-5.554, -6.047, -5.094, -3.550];
const PI: [f64; 4] = [6.490, 5.638, 4.586, 3.370];
const SIGMA: [f64; 4] = [2e-4, 5e-4, 1e-6, 2e-3];
const UPSILON: [f64; 4] = [0.02857, 0.03333, 0.08, 0.02];
const ALPHA: [f64; 2] = [2650., 1250.];
const BETA: [f64; 2] = [14.5, 36.];
const GAMMA: [f64; 2] = [0.0345, 0.0435];
const DELTA: [f64; 2] = [4.2, 0.6];
const EPS: [f64; 2] = [0.03, 0.027];
const XI: [f64; 2] = [0.031, 0.011];
const LOSS_B: [[f64; 6]; 6] = [
    [49., 14., 15., 15., 20., 25.],
    [14., 45., 16., 20., 18., 19.],
    [15., 16., 39., 10., 12., 15.],
    [15., 20., 10., 40., 14., 11.],
    [20., 18., 12., 14., 35., 17.],
    [25., 19., 15., 11., 17., 39.],
];
const LOSS_B0: [f64; 6] = [-0.3908, -0.1297, 0.7047, 0.0591, 0.2161, -0.6635];

pub fn physical(y: &[f64]) -> Point {
    std::array::from_fn(|i| LO[i] + SCALE[i] * y[i])
}
pub fn scaled(x: &Point) -> Point {
    std::array::from_fn(|i| ((x[i] - LO[i]) / SCALE[i]).clamp(0., 1.))
}
pub fn cost_components(x: &Point) -> [f64; 7] {
    let mut out = [0.; 7];
    for i in 0..4 {
        let p = x[i];
        out[i] = A[i] + B[i] * p + D[i] * p * p + (AMP[i] * (FREQ[i] * (LO[i] - p)).sin()).abs();
    }
    for j in 0..2 {
        let p = x[4 + j];
        let h = x[6 + j];
        out[4 + j] = ALPHA[j]
            + BETA[j] * p
            + GAMMA[j] * p * p
            + DELTA[j] * h
            + EPS[j] * h * h
            + XI[j] * p * h;
    }
    out[6] = 950. + 2.0109 * x[8] + 0.038 * x[8] * x[8];
    out
}
pub fn emission_components(x: &Point) -> [f64; 7] {
    let mut out = [0.; 7];
    for i in 0..4 {
        let p = x[i];
        out[i] = 1e-4 * (MU[i] + KAPPA[i] * p + PI[i] * p * p) + SIGMA[i] * (UPSILON[i] * p).exp();
    }
    out[4] = 0.00165 * x[4];
    out[5] = 0.00165 * x[5];
    out[6] = 0.0018 * x[8];
    out
}
pub fn cost(x: &Point) -> f64 {
    cost_components(x).iter().sum()
}
pub fn emission(x: &Point) -> f64 {
    emission_components(x).iter().sum()
}
pub fn cost_gradient(x: &Point) -> Point {
    let mut out = [0.; 9];
    for i in 0..4 {
        let phase = FREQ[i] * (LO[i] - x[i]);
        let s = phase.sin();
        let sign = if s.abs() <= 1e-12 { 0. } else { s.signum() };
        out[i] = B[i] + 2. * D[i] * x[i] - AMP[i] * FREQ[i] * phase.cos() * sign;
    }
    for j in 0..2 {
        out[4 + j] = BETA[j] + 2. * GAMMA[j] * x[4 + j] + XI[j] * x[6 + j];
        out[6 + j] = DELTA[j] + 2. * EPS[j] * x[6 + j] + XI[j] * x[4 + j];
    }
    out[8] = 2.0109 + 2. * 0.038 * x[8];
    out
}
pub fn emission_gradient(x: &Point) -> Point {
    let mut out = [0.; 9];
    for i in 0..4 {
        out[i] = 1e-4 * (KAPPA[i] + 2. * PI[i] * x[i])
            + SIGMA[i] * UPSILON[i] * (UPSILON[i] * x[i]).exp();
    }
    out[4] = 0.00165;
    out[5] = 0.00165;
    out[8] = 0.0018;
    out
}
fn loss_coefficient(i: usize, j: usize) -> f64 {
    let factor = if (i < 4) != (j < 4) { 0.5 } else { 1. };
    LOSS_B[i][j] * 1e-6 * factor
}
pub fn power_loss(x: &Point) -> f64 {
    let mut sum = 0.;
    for i in 0..6 {
        for j in 0..6 {
            sum += x[i] * loss_coefficient(i, j) * x[j];
        }
    }
    let linear: f64 = (0..6).map(|i| x[i] * (1e-3 * LOSS_B0[i])).sum();
    sum + linear + 0.056
}
pub fn balances(x: &Point) -> [f64; 2] {
    [
        x[..6].iter().sum::<f64>() - 600. - power_loss(x),
        x[6..].iter().sum::<f64>() - 150.,
    ]
}
pub fn balance_jacobian(x: &Point) -> [Point; 2] {
    let mut out = [[0.; 9]; 2];
    for i in 0..6 {
        out[0][i] = 1.
            - ((0..6)
                .map(|j| 2. * x[j] * loss_coefficient(j, i))
                .sum::<f64>()
                + 1e-3 * LOSS_B0[i]);
    }
    for i in 6..9 {
        out[1][i] = 1.;
    }
    out
}
pub fn polygon_margins(x: &Point) -> [f64; 4] {
    let h5 = x[6];
    let h6 = x[7];
    let low5 = (98.8 - (17.8 / 104.8) * h5).max(81. + (134. / 75.2) * (h5 - 104.8));
    let up5 = 247. - (32. / 180.) * h5;
    let low6 = if h6 <= 15.9 {
        44.
    } else if h6 <= 75. {
        44. - (4. / 59.1) * (h6 - 15.9)
    } else {
        40. + (70.2 / 60.6) * (h6 - 75.)
    };
    let up6 = 125.8_f64.min(125.8 - (15.6 / 103.2) * (h6 - 32.4));
    [x[4] - low5, up5 - x[4], x[5] - low6, up6 - x[5]]
}
pub fn minimum_margin(x: &Point) -> f64 {
    let mut margin = f64::INFINITY;
    for i in 0..9 {
        margin = margin.min(x[i] - LO[i]).min(HI[i] - x[i]);
    }
    for m in polygon_margins(x) {
        margin = margin.min(m);
    }
    margin
}
pub fn linear_region(region: usize) -> ([[f64; 9]; 8], [f64; 8]) {
    let mut a = [[0.; 9]; 8];
    let mut b = [0.; 8];
    a[0][4] = 1.;
    a[0][6] = 32. / 180.;
    b[0] = 247.;
    a[1][4] = -1.;
    a[1][6] = -17.8 / 104.8;
    b[1] = -98.8;
    a[2][4] = -1.;
    a[2][6] = 134. / 75.2;
    b[2] = (134. / 75.2) * 104.8 - 81.;
    a[3][5] = 1.;
    b[3] = 125.8;
    a[4][5] = 1.;
    a[4][7] = 15.6 / 103.2;
    b[4] = 125.8 + (15.6 / 103.2) * 32.4;
    let (s, c, lo, hi) = [
        (0., 44., 0., 15.9),
        (-4. / 59.1, 44. + (4. / 59.1) * 15.9, 15.9, 75.),
        (70.2 / 60.6, 40. - (70.2 / 60.6) * 75., 75., 135.6),
    ][region];
    a[5][5] = -1.;
    a[5][7] = s;
    b[5] = -c;
    a[6][7] = -1.;
    b[6] = -lo;
    a[7][7] = 1.;
    b[7] = hi;
    (a, b)
}

/// Separate literal arithmetic and ray casting used after optimization.
pub fn independent(x: &Point) -> (f64, f64, [f64; 2], bool) {
    let [p1, p2, p3, p4, p5, p6, h5, h6, h7] = *x;
    let c = 25.
        + 2. * p1
        + 0.008 * p1 * p1
        + (100. * (0.042 * (10. - p1)).sin()).abs()
        + 60.
        + 1.8 * p2
        + 0.003 * p2 * p2
        + (140. * (0.04 * (20. - p2)).sin()).abs()
        + 100.
        + 2.1 * p3
        + 0.0012 * p3 * p3
        + (160. * (0.038 * (30. - p3)).sin()).abs()
        + 120.
        + 2. * p4
        + 0.001 * p4 * p4
        + (180. * (0.037 * (40. - p4)).sin()).abs()
        + 2650.
        + 14.5 * p5
        + 0.0345 * p5 * p5
        + 4.2 * h5
        + 0.03 * h5 * h5
        + 0.031 * p5 * h5
        + 1250.
        + 36. * p6
        + 0.0435 * p6 * p6
        + 0.6 * h6
        + 0.027 * h6 * h6
        + 0.011 * p6 * h6
        + 950.
        + 2.0109 * h7
        + 0.038 * h7 * h7;
    let e = 1e-4 * (4.091 - 5.554 * p1 + 6.490 * p1 * p1)
        + 2e-4 * (0.02857 * p1).exp()
        + 1e-4 * (2.543 - 6.047 * p2 + 5.638 * p2 * p2)
        + 5e-4 * (0.03333 * p2).exp()
        + 1e-4 * (4.285 - 5.094 * p3 + 4.586 * p3 * p3)
        + 1e-6 * (0.08 * p3).exp()
        + 1e-4 * (5.326 - 3.550 * p4 + 3.370 * p4 * p4)
        + 2e-3 * (0.02 * p4).exp()
        + 0.00165 * (p5 + p6)
        + 0.0018 * h7;
    let mut loss = 0.;
    for i in 0..4 {
        for j in 0..4 {
            loss += x[i] * (1e-6 * LOSS_B[i][j]) * x[j];
        }
    }
    for i in 0..4 {
        for j in 4..6 {
            loss += x[i] * (1e-6 * LOSS_B[i][j]) * x[j];
        }
    }
    for i in 4..6 {
        for j in 4..6 {
            loss += x[i] * (1e-6 * LOSS_B[i][j]) * x[j];
        }
    }
    loss += (0..6).map(|i| x[i] * (1e-3 * LOSS_B0[i])).sum::<f64>() + 0.056;
    (
        c,
        e,
        [
            x[..6].iter().sum::<f64>() - 600. - loss,
            h5 + h6 + h7 - 150.,
        ],
        inside_polygon(h5, p5, &V5) && inside_polygon(h6, p6, &V6),
    )
}
fn inside_polygon(h: f64, p: f64, vertices: &[[f64; 2]]) -> bool {
    let mut inside = false;
    for i in 0..vertices.len() {
        let a = vertices[i];
        let b = vertices[(i + 1) % vertices.len()];
        let v = [b[0] - a[0], b[1] - a[1]];
        let z = [h - a[0], p - a[1]];
        let dot = z[0] * v[0] + z[1] * v[1];
        let norm = v[0].hypot(v[1]);
        if (v[0] * z[1] - v[1] * z[0]).abs() <= 1e-6 * norm
            && dot >= -1e-6
            && dot <= v[0] * v[0] + v[1] * v[1] + 1e-6
        {
            return true;
        }
        if (a[1] > p) != (b[1] > p) && h < (b[0] - a[0]) * (p - a[1]) / (b[1] - a[1]) + a[0] {
            inside = !inside;
        }
    }
    inside
}
