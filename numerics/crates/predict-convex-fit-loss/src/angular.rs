//! Angular support-function examples and exact cosine-patch references.
//!
//! All reported numbers are computed here. Historical outputs are comparison
//! data only; they are never inputs to a cap equation or a QP objective.

use crate::hp::{self, f, int, F};
use crate::io::write_output;
use anyhow::{bail, ensure, Result};
use serde_json::{json, Map, Value};

use crate::angular_qp;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Family {
    Cosine,
    Nested,
    Fourfold,
    Twoharmonic,
    Representation,
}

impl Family {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Cosine => "cosine",
            Self::Nested => "nested",
            Self::Fourfold => "fourfold",
            Self::Twoharmonic => "twoharmonic",
            Self::Representation => "representation",
        }
    }
    fn contacts(self) -> i64 {
        match self {
            Self::Fourfold => 4,
            Self::Twoharmonic => 6,
            Self::Representation => 2,
            _ => 1,
        }
    }
    fn tmax(self) -> &'static str {
        match self {
            Self::Fourfold => "0.02",
            Self::Twoharmonic => "0.0048",
            Self::Representation => "0.5",
            _ => "0.1",
        }
    }
    fn limit(self) -> F {
        hp::pi()
            / int(match self {
                Self::Twoharmonic => 6,
                Self::Representation => 3,
                _ => 4,
            })
    }
    fn data(self) -> (F, F) {
        let e = int(1).exp();
        match self {
            Self::Cosine => (e.clone(), int(3) * e / int(2)),
            Self::Nested => (e.clone(), int(3) * e),
            Self::Fourfold => (int(15), int(8)),
            Self::Twoharmonic => (int(143), f("53.1")),
            Self::Representation => (int(1), int(2)),
        }
    }
    fn coefficient(self) -> F {
        let (k, l) = self.data();
        int(self.contacts() * 20) * int(5).sqrt() / int(567) * k.pow(&f("4.5")) / l.pow(&f("2.5"))
    }
    pub(super) fn coefficient64(self) -> f64 {
        let (k, l) = match self {
            Self::Cosine => (std::f64::consts::E, 1.5 * std::f64::consts::E),
            Self::Nested => (std::f64::consts::E, 3. * std::f64::consts::E),
            Self::Fourfold => (15., 8.),
            Self::Twoharmonic => (143., 53.1),
            Self::Representation => (1., 2.),
        };
        self.contacts() as f64 * 20. * 5_f64.sqrt() / 567. * k.powf(4.5) / l.powf(2.5)
    }
    fn target(self, t: &F, x: &F) -> F {
        match self {
            Self::Cosine => ((int(1) + t) * x.cos()).exp(),
            Self::Nested => ((int(1) + t) * (x.cos() - int(1)).exp()).exp(),
            Self::Fourfold => int(1) + (int(1) / int(15) + t) * (int(4) * x).cos(),
            Self::Twoharmonic => {
                int(1)
                    + f("0.01") * (int(6) * x).cos()
                    + (int(1) / int(220) + t) * (int(12) * x).cos()
            }
            Self::Representation => int(1) + (int(1) + t) * (int(2) * x).cos() / int(3),
        }
    }
    fn prime(self, t: &F, x: &F) -> F {
        match self {
            Self::Cosine => -self.target(t, x) * (int(1) + t) * x.sin(),
            Self::Nested => -self.target(t, x) * (int(1) + t) * (x.cos() - int(1)).exp() * x.sin(),
            Self::Fourfold => -int(4) * (int(1) / int(15) + t) * (int(4) * x).sin(),
            Self::Twoharmonic => {
                -f("0.06") * (int(6) * x).sin()
                    - int(12) * (int(1) / int(220) + t) * (int(12) * x).sin()
            }
            Self::Representation => -int(2) * (int(1) + t) * (int(2) * x).sin() / int(3),
        }
    }
    fn stiffness(self, t: &F, x: &F) -> F {
        let a = int(1) + t;
        let s = x.cos();
        match self {
            Self::Cosine => self.target(t, x) * (int(1) - &a * &s + a.powi(2) * x.sin().powi(2)),
            Self::Nested => {
                let u = (&s - int(1)).exp();
                self.target(t, x)
                    * (int(1) - &a * &s * &u
                        + (int(1) - s.powi(2)) * (&a * &u + a.powi(2) * u.powi(2)))
            }
            Self::Fourfold => int(1) - (int(1) + int(15) * t) * (int(4) * x).cos(),
            Self::Twoharmonic => {
                int(1)
                    - f("0.35") * (int(6) * x).cos()
                    - (f("0.65") + int(143) * t) * (int(12) * x).cos()
            }
            Self::Representation => int(1) - a * (int(2) * x).cos(),
        }
    }
    pub(super) fn target64(self, t: f64, x: f64) -> f64 {
        match self {
            Self::Cosine => ((1. + t) * x.cos()).exp(),
            Self::Nested => ((1. + t) * (x.cos() - 1.).exp()).exp(),
            Self::Fourfold => 1. + (1. / 15. + t) * (4. * x).cos(),
            Self::Twoharmonic => 1. + 0.01 * (6. * x).cos() + (1. / 220. + t) * (12. * x).cos(),
            Self::Representation => 1. + (1. + t) * (2. * x).cos() / 3.,
        }
    }
    pub(super) fn curvature64(self, t: f64, x: f64) -> f64 {
        match self {
            Self::Cosine => {
                self.target64(t, x) * (1. - (1. + t) * x.cos() + (1. + t).powi(2) * x.sin().powi(2))
            }
            Self::Nested => {
                let b = (1. + t) * (x.cos() - 1.).exp();
                b.exp() * (1. - b * x.cos() + (b + b * b) * x.sin().powi(2))
            }
            Self::Fourfold => 1. - (1. + 15. * t) * (4. * x).cos(),
            Self::Twoharmonic => 1. - 0.35 * (6. * x).cos() - (0.65 + 143. * t) * (12. * x).cos(),
            Self::Representation => 1. - (1. + t) * (2. * x).cos(),
        }
    }
    fn prime64(self, t: f64, x: f64) -> f64 {
        match self {
            Self::Cosine => -self.target64(t, x) * (1. + t) * x.sin(),
            Self::Nested => -self.target64(t, x) * (1. + t) * (x.cos() - 1.).exp() * x.sin(),
            Self::Fourfold => -4. * (1. / 15. + t) * (4. * x).sin(),
            Self::Twoharmonic => -0.06 * (6. * x).sin() - 12. * (1. / 220. + t) * (12. * x).sin(),
            Self::Representation => -2. * (1. + t) * (2. * x).sin() / 3.,
        }
    }
}

const FAMILIES: [Family; 4] = [
    Family::Cosine,
    Family::Nested,
    Family::Fourfold,
    Family::Twoharmonic,
];
const EXP_GRID: [&str; 8] = [
    "0.1", "0.05", "0.02", "0.01", "0.005", "0.002", "0.001", "0.0001",
];
const BUDGETS: [&str; 3] = ["1e-6", "1e-8", "1e-10"];
const HP_ORDER: usize = 128;

/// Safeguarded secant after ten bisections. Stops on both a relative residual
/// and a small step; the initial sign-changing bracket never uses the law.
fn root<Func: Fn(&F) -> Result<F>>(function: Func, mut lo: F, mut hi: F) -> Result<F> {
    let mut flo = function(&lo)?;
    let mut fhi = function(&hi)?;
    ensure!(
        flo < int(0) && fhi > int(0),
        "angular root lacks a sign-changing bracket"
    );
    let initial_scale = if flo.abs() > fhi.abs() {
        flo.abs()
    } else {
        fhi.abs()
    };
    let tol = f(&format!("1e-{}", hp::precision() + 2));
    for _ in 0..10 {
        let m = (&lo + &hi) / int(2);
        let fm = function(&m)?;
        if fm < int(0) {
            lo = m;
            flo = fm
        } else {
            hi = m;
            fhi = fm
        }
    }
    let mut x0 = lo.clone();
    let mut y0 = flo.clone();
    let mut x1 = hi.clone();
    let mut y1 = fhi.clone();
    for _ in 0..(hp::precision_bits() * 2) {
        let denominator = &y1 - &y0;
        let mut x = if denominator.is_zero() {
            (&lo + &hi) / int(2)
        } else {
            &x1 - &y1 * (&x1 - &x0) / denominator
        };
        if x <= lo || x >= hi {
            x = (&lo + &hi) / int(2)
        }
        let y = function(&x)?;
        ensure!(y.is_finite(), "nonfinite angular root residual");
        if y.is_zero()
            || ((y.abs() <= &tol * &initial_scale)
                && ((&x - &x1).abs() <= &tol * (int(1) + x.abs())))
        {
            return Ok(x);
        }
        if (&hi - &lo).abs() <= &tol * (int(1) + x.abs()) {
            return Ok(x);
        }
        if y < int(0) {
            lo = x.clone();
            flo = y.clone()
        } else {
            hi = x.clone();
            fhi = y.clone()
        }
        x0 = x1;
        y0 = y1;
        x1 = x;
        y1 = y;
        // Equal secant abscissae can occur at rounding scale; use the bracket.
        if x0 == x1 {
            x0 = lo.clone();
            y0 = flo.clone();
            x1 = hi.clone();
            y1 = fhi.clone();
        }
    }
    bail!("angular scalar root exceeded its iteration limit")
}

fn moment(fam: Family, t: &F, b: &F, order: usize) -> F {
    let amp = fam.target(t, b) / b.cos();
    // The original trigonometric families have analytic moments.
    let cm = |k: i64| {
        ((int(k - 1) * b).sin() / int(k - 1) + (int(k + 1) * b).sin() / int(k + 1)) / int(2)
    };
    let trig = match fam {
        Family::Fourfold => Some(b.sin() + (int(1) / int(15) + t) * cm(4)),
        Family::Twoharmonic => Some(b.sin() + f("0.01") * cm(6) + (int(1) / int(220) + t) * cm(12)),
        Family::Representation => Some(b.sin() + (int(1) + t) * cm(2) / int(3)),
        _ => None,
    };
    if let Some(m) = trig {
        amp * (b / int(2) + (int(2) * b).sin() / int(4)) - m
    } else {
        hp::integrate(
            |x| (&amp * x.cos() - fam.target(t, x)) * x.cos(),
            &int(0),
            b,
            order,
        )
    }
}

#[derive(Clone)]
struct Cap {
    t: F,
    beta: F,
    amplitude: F,
    minimum: F,
    loss: F,
    moment: F,
    jump: F,
    qjoin: F,
    qlimit: F,
    jlimit: F,
    mu: Vec<F>,
    quadrature_change: F,
}
impl Cap {
    fn value(&self) -> Value {
        json!({"t":self.t.decimal(),"E_disk":self.loss.decimal(),
        "beta":self.beta.decimal(),"cap_amplitude":self.amplitude.decimal(),"R_min_angle":self.minimum.decimal(),
        "balance_residual":self.moment.decimal(),"right_join_derivative_jump":self.jump.decimal(),
        "q_at_join":self.qjoin.decimal(),"q_at_cell_halfperiod":self.qlimit.decimal(),
        "balance_at_geometric_limit":self.jlimit.decimal(),"mu_samples_fractions":[0.,0.25,0.5,0.75],
        "mu_samples":self.mu.iter().map(F::decimal).collect::<Vec<_>>(),
        "loss_relative_quadrature_change_96_128":self.quadrature_change.decimal(),
        "finite_range_check":true})
    }
}
fn cap_core(fam: Family, t: &F, diagnostics: bool) -> Result<Cap> {
    ensure!(
        *t > int(0) && *t <= f(fam.tmax()),
        "{} parameter outside checked range",
        fam.name()
    );
    let limit = fam.limit();
    let d = |x: &F| fam.prime(t, x) * x.cos() + fam.target(t, x) * x.sin();
    let mut lo = &limit / int(1024);
    for _ in 0..256 {
        if d(&lo) < int(0) {
            break;
        }
        lo = lo / int(2);
    }
    let minimum = root(|x| Ok(d(x)), lo, limit.clone())?;
    let beta = root(
        |x| Ok(moment(fam, t, x, HP_ORDER)),
        minimum.clone(),
        limit.clone(),
    )?;
    let amplitude = fam.target(t, &beta) / beta.cos();
    let residual = |x: &F| &amplitude * x.cos() - fam.target(t, x);
    let loss = int(fam.contacts()) / int(2)
        * hp::integrate(|x| residual(x).powi(2), &int(0), &beta, HP_ORDER);
    let mut mu = Vec::new();
    let mut quadrature_change = int(0);
    if diagnostics {
        let other = int(fam.contacts()) / int(2)
            * hp::integrate(|x| residual(x).powi(2), &int(0), &beta, 96);
        quadrature_change = (&other / &loss - int(1)).abs();
        for fraction in ["0", "0.25", "0.5", "0.75"] {
            let x = &beta * f(fraction);
            mu.push(hp::integrate(
                |s| (s - &x).sin() * residual(s),
                &x,
                &beta,
                HP_ORDER,
            ));
        }
    }
    let out = Cap {
        t: t.clone(),
        minimum,
        loss,
        amplitude: amplitude.clone(),
        moment: moment(fam, t, &beta, HP_ORDER),
        jump: d(&beta) / beta.cos(),
        qjoin: fam.stiffness(t, &beta),
        qlimit: fam.stiffness(t, &limit),
        jlimit: moment(fam, t, &limit, HP_ORDER),
        mu,
        quadrature_change,
        beta,
    };
    ensure!(
        out.loss > int(0)
            && out.jump > int(0)
            && out.qjoin > int(0)
            && out.qlimit > int(0)
            && out.jlimit > int(0),
        "{} cap witness failed sign checks",
        fam.name()
    );
    if diagnostics {
        ensure!(
            out.mu.iter().all(|x| *x > int(0)),
            "angular dual samples are not positive"
        );
    }
    Ok(out)
}
fn budget_root(fam: Family, epsilon: &F) -> Result<F> {
    let hi = f(fam.tmax());
    let mut lo = &hi / int(1024);
    for _ in 0..256 {
        if cap_core(fam, &lo, false)?.loss < *epsilon {
            break;
        }
        lo = lo / int(2);
    }
    root(|t| Ok(cap_core(fam, t, false)?.loss - epsilon), lo, hi)
}

fn recovery_cosine(t: &F, cap: &Cap) -> Result<Value> {
    let target = (int(10) * t / int(3)).sqrt();
    let beta = root(
        |x| Ok(x.sin() / x.cos() - &target),
        int(0),
        hp::pi() / int(4),
    )?;
    let amplitude = Family::Cosine.target(t, &beta) / beta.cos();
    let loss = hp::integrate(
        |x| (&amplitude * x.cos() - Family::Cosine.target(t, x)).powi(2),
        &int(0),
        &beta,
        HP_ORDER,
    ) / int(2);
    let a = int(1) + t;
    let q = int(1) - &a * beta.cos() + a.powi(2) * beta.sin().powi(2);
    let jump = Family::Cosine.target(t, &beta) * beta.sin() * (int(1) / beta.cos() - a);
    ensure!(
        q > int(0) && jump > int(0),
        "cosine recovery joins are not positive"
    );
    Ok(
        json!({"beta_recovery":beta.decimal(),"cap_coefficient_recovery":amplitude.decimal(),
        "recovery_disk_loss":loss.decimal(),"recovery_over_optimum":(&loss/&cap.loss).decimal(),
        "recovery_outside_q_bracket_at_join":q.decimal(),"recovery_derivative_jump":jump.decimal()}),
    )
}

fn precision_run(digits: usize) -> Result<Value> {
    hp::set_precision(digits);
    let mut all = Map::new();
    for fam in FAMILIES {
        eprintln!("angular: {} at {} decimal digits", fam.name(), digits);
        let c = fam.coefficient();
        let (k, l) = fam.data();
        let mut budgets = Vec::new();
        let mut scan = Vec::new();
        for eps in BUDGETS {
            let epsilon = f(eps);
            let tp = (&epsilon / &c).pow(&(int(2) / int(9)));
            let tr = budget_root(fam, &epsilon)?;
            let at_pred = cap_core(fam, &tp, true)?;
            let at_ref = cap_core(fam, &tr, true)?;
            let deviation = &tp / &tr - int(1);
            let mut row = json!({"epsilon":epsilon.decimal(),"t_pred":tp.decimal(),"t_ref":tr.decimal(),
                "parameter_relative_deviation":deviation.decimal(),"relative_deviation_percent":(int(100)*deviation).decimal(),
                "E_at_tpred_over_budget":(&at_pred.loss/&epsilon).decimal(),
                "root_relative_residual":(&at_ref.loss/&epsilon-int(1)).decimal(),
                "at_tpred":at_pred.value(),"at_tref":at_ref.value()});
            if fam == Family::Cosine {
                row["recovery"] = recovery_cosine(&tp, &at_pred)?;
            }
            budgets.push(row);
        }
        let base = (f("1e-8") / &c).pow(&(int(2) / int(9)));
        let mut previous: Option<Cap> = None;
        for factor in ["2", "1", "0.5", "0.25"] {
            let t = &base * f(factor);
            let cap = cap_core(fam, &t, true)?;
            let pred = &c * t.pow(&f("4.5"));
            let mut row = cap.value();
            row["factor"] = json!(factor);
            row["predicted_loss"] = json!(pred.decimal());
            row["reference_over_prediction"] = json!((&cap.loss / pred).decimal());
            row["slope_from_previous"] = previous.as_ref().map_or(Value::Null, |p| {
                json!(((&p.loss / &cap.loss).ln() / (&p.t / &t).ln()).decimal())
            });
            scan.push(row);
            previous = Some(cap);
        }
        let mut rows = Vec::new();
        if fam == Family::Cosine {
            for tstr in EXP_GRID {
                let t = f(tstr);
                let cap = cap_core(fam, &t, true)?;
                let pred = &c * t.pow(&f("4.5"));
                let mut row = cap.value();
                row["predicted_disk_loss"] = json!(pred.decimal());
                row["reference_over_prediction"] = json!((&cap.loss / &pred).decimal());
                row["prediction_relative_error"] = json!((&pred / &cap.loss - int(1)).decimal());
                row["recovery"] = recovery_cosine(&t, &cap)?;
                rows.push(row);
            }
        }
        all.insert(fam.name().into(),json!({"contacts":fam.contacts(),"kappa":k.decimal(),"lambda":l.decimal(),
            "C_disk":c.decimal(),"reference_valid_t_interval":["0",fam.tmax()],"geometric_halfwidth_limit":fam.limit().decimal(),
            "budgets":budgets,"scaling_scan":scan,"rows":rows}));
    }
    Ok(Value::Object(all))
}

fn expm1_minus_x(x: f64) -> f64 {
    let mut term = x * x / 2.;
    let mut total = term;
    for k in 3..1000 {
        term *= x / k as f64;
        let previous = total;
        total += term;
        if total == previous {
            break;
        }
    }
    total
}
fn bisect64<Func: Fn(f64) -> f64>(function: Func, mut lo: f64, mut hi: f64) -> Result<f64> {
    ensure!(
        function(lo) < 0. && function(hi) > 0.,
        "binary64 angular root lacks sign change"
    );
    for _ in 0..100 {
        let mid = (lo + hi) / 2.;
        if mid == lo || mid == hi {
            return Ok(mid);
        }
        let val = function(mid);
        ensure!(val.is_finite(), "nonfinite binary64 cap moment");
        if val == 0. {
            return Ok(mid);
        }
        if val < 0. {
            lo = mid
        } else {
            hi = mid
        }
    }
    Ok((lo + hi) / 2.)
}
fn independent_cap(fam: Family, t: f64, order: usize) -> Result<Value> {
    let limit = std::f64::consts::PI / if fam == Family::Twoharmonic { 6. } else { 4. };
    let d = |x: f64| fam.prime64(t, x) * x.cos() + fam.target64(t, x) * x.sin();
    let mut lo = limit / 1024.;
    for _ in 0..128 {
        if d(lo) < 0. {
            break;
        }
        lo /= 2.;
    }
    let minimum = bisect64(d, lo, limit)?;
    let (z, w) = crate::quadrature::gauss_legendre(order);
    let integrate = |fun: &dyn Fn(f64) -> f64, b: f64| {
        b / 2.
            * z.iter()
                .zip(&w)
                .map(|(x, weight)| weight * fun(b / 2. * (x + 1.)))
                .sum::<f64>()
    };
    let residual = |x: f64, b: f64| {
        if fam == Family::Cosine {
            let dc = 2. * ((b + x) / 2.).sin() * ((b - x) / 2.).sin();
            let sec_minus_a = 2. * (b / 2.).sin().powi(2) / b.cos() - t;
            ((1. + t) * b.cos()).exp() * (dc * sec_minus_a - expm1_minus_x((1. + t) * dc))
        } else {
            fam.target64(t, b) / b.cos() * x.cos() - fam.target64(t, x)
        }
    };
    let moment = |b: f64| integrate(&|x| residual(x, b) * x.cos(), b);
    let beta = bisect64(moment, minimum, limit)?;
    let loss = fam.contacts() as f64 / 2. * integrate(&|x| residual(x, beta).powi(2), beta);
    Ok(
        json!({"t":t,"beta":beta,"E_disk":loss,"balance_residual":moment(beta),"quadrature_order":order}),
    )
}

fn numeric(v: &Value) -> Result<f64> {
    if let Some(n) = v.as_f64() {
        return Ok(n);
    }
    v.as_str()
        .ok_or_else(|| anyhow::anyhow!("expected decimal string"))?
        .parse()
        .map_err(Into::into)
}
fn precision_comparison(a: &Value, b: &Value, path: &str, out: &mut Vec<Value>) {
    match (a, b) {
        (Value::Object(x), Value::Object(y)) => {
            for (k, v) in x {
                if let Some(w) = y.get(k) {
                    precision_comparison(v, w, &format!("{path}/{k}"), out)
                }
            }
        }
        (Value::Array(x), Value::Array(y)) => {
            for (i, (v, w)) in x.iter().zip(y).enumerate() {
                precision_comparison(v, w, &format!("{path}/{i}"), out)
            }
        }
        (Value::String(x), Value::String(y)) => {
            if x.parse::<f64>().is_ok() && y.parse::<f64>().is_ok() {
                // Tiny residuals need absolute comparisons; they are not accuracy denominators.
                if !path.contains("residual") && !path.contains("quadrature_change") {
                    let u = f(x);
                    let v = f(y);
                    if !v.is_zero() {
                        out.push(json!({"pointer":path,"relative_difference":(u/v-int(1)).abs().decimal()}));
                    }
                }
            }
        }
        _ => {}
    }
}

fn verification(raw: &Value) -> Result<Value> {
    hp::set_precision(100);
    let mut precision = Vec::new();
    precision_comparison(&raw["60"], &raw["90"], "", &mut precision);
    let mut max_precision = int(0);
    for r in &precision {
        let difference = f(r["relative_difference"].as_str().unwrap());
        if difference > max_precision {
            max_precision = difference
        }
    }
    let mut independent = Vec::new();
    let mut ranges = Map::new();
    let mut max_hp_quadrature = int(0);
    for fam in FAMILIES {
        let values = &raw["90"][fam.name()];
        let mut points = Vec::new();
        for (i, row) in values["budgets"].as_array().unwrap().iter().enumerate() {
            points.push((format!("budgets/{i}/at_tpred"), &row["at_tpred"]));
            points.push((format!("budgets/{i}/at_tref"), &row["at_tref"]));
        }
        for (i, row) in values["scaling_scan"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
        {
            points.push((format!("scaling_scan/{i}"), row));
        }
        if fam == Family::Cosine {
            for (i, row) in values["rows"].as_array().unwrap().iter().enumerate() {
                points.push((format!("rows/{i}"), row));
            }
        }
        let mut tmin = f64::INFINITY;
        let mut tmax = 0_f64;
        for (site, reference) in &points {
            let qchange = f(reference["loss_relative_quadrature_change_96_128"]
                .as_str()
                .unwrap());
            if qchange > max_hp_quadrature {
                max_hp_quadrature = qchange;
            }
            let t = numeric(&reference["t"])?;
            let e = numeric(&reference["E_disk"])?;
            ensure!(
                t > 0. && t <= fam.tmax().parse::<f64>()?,
                "range check failed"
            );
            tmin = tmin.min(t);
            tmax = tmax.max(t);
            let orders = if fam == Family::Cosine {
                [96, 192]
            } else {
                [64, 128]
            };
            let a = independent_cap(fam, t, orders[0])?;
            let b = independent_cap(fam, t, orders[1])?;
            let ea = numeric(&a["E_disk"])?;
            let eb = numeric(&b["E_disk"])?;
            independent.push(json!({"family":fam.name(),"site":site,"reference":reference,
                "gauss_coarse":a,"gauss_fine":b,"relative_fine_vs_hp90":eb/e-1.,"relative_coarse_vs_fine":ea/eb-1.}));
        }
        ranges.insert(fam.name().into(),json!({"range":[0.,fam.tmax().parse::<f64>()?],"tested_parameters":points.len(),"minimum":tmin,"maximum":tmax,"passed":true}));
    }
    let max_independent = independent
        .iter()
        .map(|r| r["relative_fine_vs_hp90"].as_f64().unwrap().abs())
        .fold(0_f64, f64::max);
    let max_gauss = independent
        .iter()
        .map(|r| r["relative_coarse_vs_fine"].as_f64().unwrap().abs())
        .fold(0_f64, f64::max);
    let precision_pass = max_precision < f("1e-50");
    let hp_quadrature_pass = max_hp_quadrature < f("1e-50");
    let independent_pass = max_independent < 1e-8 && max_gauss < 1e-8;
    Ok(
        json!({"precision_60_vs_90":precision,"max_precision_relative_difference":max_precision.decimal(),
        "independent_bisection_gauss":independent,"max_abs_fine_relative_error":max_independent,
        "max_abs_coarse_fine_relative_difference":max_gauss,"range_checks":ranges,
        "max_hp_relative_quadrature_change":max_hp_quadrature.decimal(),
        "precision_consistency_passed":precision_pass,"hp_quadrature_consistency_passed":hp_quadrature_pass,
        "independent_consistency_passed":independent_pass,
        "check_thresholds":{"precision_relative":"1e-50","hp_quadrature_relative":"1e-50","binary64_relative":1e-8}}),
    )
}

fn representation() -> Result<Value> {
    hp::set_precision(90);
    let mut rows = Vec::new();
    let mut largest_identity_residual = int(0);
    let mut largest_loss_difference = int(0);
    for ts in [
        "0.5", "0.2", "0.1", "0.05", "0.02", "0.01", "0.005", "0.002", "0.001",
    ] {
        let t = f(ts);
        let a = int(1) + &t / int(19);
        let b = int(1) / int(3) + &t / int(57);
        let integrated = int(2) * hp::pi() * t.powi(2) / int(19);
        let direct = hp::integrate(
            |x| (&a + &b * (int(2) * x).cos() - Family::Representation.target(&t, x)).powi(2),
            &(-hp::pi()),
            &hp::pi(),
            HP_ORDER,
        );
        // The representation example uses an interior pi/3 bracket, below
        // its pi/2 symmetry half-cell and away from the singular secant.
        let cap = cap_core(Family::Representation, &t, true)?;
        let full = int(4) * &cap.loss;
        let prediction = int(4) * Family::Representation.coefficient() * t.pow(&f("4.5"));
        let mut identity_checks = Vec::new();
        for (offset_a, offset_b) in [("0.1", "0"), ("1", "0.2"), ("1", "-0.2")] {
            let aa = &a + f(offset_a);
            let bb = &b + f(offset_b);
            let q =
                |u: &F, v: &F| (u - int(1)).powi(2) + (v - (int(1) + &t) / int(3)).powi(2) / int(2);
            let lhs = q(&aa, &bb) - q(&a, &b);
            let rhs = (&aa - &a).powi(2)
                + (&bb - &b).powi(2) / int(2)
                + int(2) * &t / int(19) * (&aa - int(3) * &bb);
            ensure!(
                aa >= int(3) * bb.abs(),
                "representation sample is infeasible"
            );
            let difference = lhs - rhs;
            if difference.abs() > largest_identity_residual {
                largest_identity_residual = difference.abs();
            }
            identity_checks
                .push(json!({"a":aa.decimal(),"b":bb.decimal(),"difference":difference.decimal()}));
        }
        let loss_difference = (&direct / &integrated - int(1)).abs();
        if loss_difference > largest_loss_difference {
            largest_loss_difference = loss_difference;
        }
        rows.push(json!({"t":ts,"optimal_a":a.decimal(),"optimal_b":b.decimal(),
            "constraint_a_minus_3b":(&a-int(3)*&b).decimal(),"span_integrated_loss":integrated.decimal(),
            "span_direct_integrated_loss":direct.decimal(),"span_direct_relative_difference":(&direct/&integrated-int(1)).decimal(),
            "full_support_integrated_loss":full.decimal(),"full_support_predicted_loss":prediction.decimal(),
            "full_reference_over_prediction":(&full/prediction).decimal(),"span_over_full":(integrated/full).decimal(),
            "quadratic_identity_samples":identity_checks,"cap":cap.value()}));
    }
    Ok(
        json!({"target":"1+(1+t)*cos(2 theta)/3","t_interval":[0.,0.5],"span":["1","cos(2 theta)"],
        "feasibility":"a >= 3 |b|","span_loss_formula":"2 pi t^2 / 19","span_exponent":2,
        "full_support_exponent":4.5,"full_support_angular_coefficient":(int(20)*int(10).sqrt()/int(567)).decimal(),
        "loss_normalization":"integrated angular squared error (not disk error)","rows":rows,
        "max_quadratic_identity_absolute_residual":largest_identity_residual.decimal(),
        "max_exact_loss_relative_difference":largest_loss_difference.decimal(),
        "exact_span_loss_numerical_check_passed":largest_identity_residual<f("1e-70")&&largest_loss_difference<f("1e-70")}),
    )
}

fn table4(raw: &Value, qps: &Value) -> Result<Value> {
    let mut rows = Vec::new();
    let mut max_added_error = 0_f64;
    let mut max_added_mesh_change = 0_f64;
    let mut all_added_available = true;
    for fam in FAMILIES {
        let values = &raw["90"][fam.name()];
        let mut ratios = Vec::new();
        for (i, eps) in BUDGETS.iter().enumerate() {
            let b = &values["budgets"][i];
            let record = json!({"family":fam.name(),"epsilon":eps.parse::<f64>()?,"C_disk":numeric(&values["C_disk"] )?,
                "t_pred":numeric(&b["t_pred"] )?,"t_ref":numeric(&b["t_ref"] )?,
                "parameter_deviation_percent":numeric(&b["relative_deviation_percent"] )?,
                "E_at_tpred_over_budget":numeric(&b["E_at_tpred_over_budget"] )?});
            ratios.push(record);
        }
        let actual = qps["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["family"] == fam.name() && r["batch"] == "budget" && r["n"] == 4096);
        let mut qp = actual.cloned().unwrap_or(Value::Null);
        if let Some(actual) = actual.filter(|r| {
            r["solver_returned_solution"].as_bool() == Some(true)
                && r["historical_lift_numerically_feasible"].as_bool() == Some(true)
        }) {
            let corrected = if fam == Family::Cosine {
                numeric(&actual["lifted_feasible_candidate_angular_loss"])? / 4.
            } else {
                numeric(&actual["lifted_disk_loss"])?
            };
            qp["corrected_loss"] = json!(corrected);
            qp["corrected_loss_over_budget_percent"] = json!(100. * corrected / 1e-8);
            let reference = numeric(&values["budgets"][1]["at_tpred"]["E_disk"])?;
            qp["corrected_relative_difference_from_reference"] = json!(corrected / reference - 1.);
            if fam != Family::Cosine {
                max_added_error = max_added_error.max((corrected / reference - 1.).abs());
                let change =
                    &qps["postprocessing"]["budget_2048_to_4096_relative_changes"][fam.name()];
                if !change.is_null() {
                    max_added_mesh_change = max_added_mesh_change.max(numeric(change)?);
                } else {
                    all_added_available = false;
                }
            }
        } else if fam != Family::Cosine {
            all_added_available = false;
        }
        rows.push(json!({"family":fam.name(),"budgets":ratios,"qp_at_budget_1e8":qp}));
    }
    Ok(
        json!({"rows":rows,"unit_disk_loss_equals_angular_loss_times":0.25,"prediction_coefficients_fitted":false,
        "all_added_budget_qps_available":all_added_available,
        "max_added_qp_corrected_relative_error":if all_added_available{json!(max_added_error)}else{Value::Null},
        "max_added_budget_2048_to_4096_relative_change":if all_added_available{json!(max_added_mesh_change)}else{Value::Null}}),
    )
}

pub fn run() -> Result<()> {
    let mut raw = Map::new();
    for dps in [60, 90] {
        raw.insert(dps.to_string(), precision_run(dps)?);
    }
    let raw = Value::Object(raw);
    let checks = verification(&raw)?;
    let references_ok = checks["precision_consistency_passed"].as_bool() == Some(true)
        && checks["hp_quadrature_consistency_passed"].as_bool() == Some(true)
        && checks["independent_consistency_passed"].as_bool() == Some(true);
    let reference = json!({"metadata":{"precision_digits":[60,90],"high_precision_gauss_order":HP_ORDER,
        "quadrature_check_order":96,"root_method":"bracketed safeguarded secant", "arithmetic":"astro-float, nearest rounding with 64 guard bits",
        "evidence_status":"floating-point numerical evaluation and dual witness diagnostics", "loss":"unnormalized unit disk area integral; angular squared loss / 4",
        "source":"09_sec6-3_table4/reference and exponential_cosine cap equations"},"raw":raw,"verification":checks});
    write_output("angular", "references", &reference)?;
    write_output(
        "angular",
        "range_checks",
        &reference["verification"]["range_checks"],
    )?;
    ensure!(
        references_ok,
        "angular reference precision/quadrature comparison failed; see references output"
    );
    write_output("angular", "representation", &representation()?)?;
    let qps = angular_qp::run()?;
    write_output("angular", "table4", &table4(&reference["raw"], &qps)?)?;
    Ok(())
}
