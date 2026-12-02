//! Table 3 and the composite angular example: derivative and scale checks.
//!
//! Truncated Taylor arithmetic computes x-derivatives, while a dual component
//! differentiates in t. No tabulated contact coefficient is substituted into
//! the differentiation path.

use crate::hp::{self, f, int, F};
use crate::io::write_output;
use anyhow::{ensure, Result};
use serde_json::{json, Value};

#[derive(Clone)]
struct Dual {
    value: F,
    dt: F,
}
impl Dual {
    fn constant(value: F) -> Self {
        Self { value, dt: int(0) }
    }
    fn zero() -> Self {
        Self::constant(int(0))
    }
    fn add(&self, b: &Self) -> Self {
        Self {
            value: &self.value + &b.value,
            dt: &self.dt + &b.dt,
        }
    }
    fn scale(&self, s: &F) -> Self {
        Self {
            value: &self.value * s,
            dt: &self.dt * s,
        }
    }
    fn mul(&self, b: &Self) -> Self {
        Self {
            value: &self.value * &b.value,
            dt: &self.dt * &b.value + &self.value * &b.dt,
        }
    }
    fn exp(&self) -> Self {
        let value = self.value.exp();
        Self {
            dt: &value * &self.dt,
            value,
        }
    }
}

const ORDER: usize = 8;
#[derive(Clone)]
struct Jet(Vec<Dual>);
impl Jet {
    fn zero() -> Self {
        Self(vec![Dual::zero(); ORDER + 1])
    }
    fn constant(value: F) -> Self {
        let mut a = Self::zero();
        a.0[0] = Dual::constant(value);
        a
    }
    fn monomial(power: usize, value: F) -> Self {
        let mut a = Self::zero();
        a.0[power] = Dual::constant(value);
        a
    }
    fn parameter() -> Self {
        let mut a = Self::zero();
        a.0[0].dt = int(1);
        a
    }
    fn add(&self, b: &Self) -> Self {
        Self(self.0.iter().zip(&b.0).map(|(x, y)| x.add(y)).collect())
    }
    fn scale(&self, s: &F) -> Self {
        Self(self.0.iter().map(|a| a.scale(s)).collect())
    }
    fn mul(&self, b: &Self) -> Self {
        let mut out = Self::zero();
        for n in 0..=ORDER {
            for k in 0..=n {
                out.0[n] = out.0[n].add(&self.0[k].mul(&b.0[n - k]));
            }
        }
        out
    }
    /// For g=exp(a), n*g_n=sum_{k=1}^n k*a_k*g_{n-k}.
    fn exp(&self) -> Self {
        let mut out = Self::zero();
        out.0[0] = self.0[0].exp();
        for n in 1..=ORDER {
            let mut sum = Dual::zero();
            for k in 1..=n {
                sum = sum.add(&self.0[k].mul(&out.0[n - k]).scale(&int(k as i64)));
            }
            out.0[n] = sum.scale(&(int(1) / int(n as i64)));
        }
        out
    }
    fn derivative2(&self) -> Self {
        let mut out = Self::zero();
        for n in 0..=(ORDER - 2) {
            out.0[n] = self.0[n + 2].scale(&int(((n + 2) * (n + 1)) as i64));
        }
        out
    }
}
fn factorial(n: usize) -> F {
    (1..=n).fold(int(1), |a, j| a * int(j as i64))
}

fn target_jet(name: &str) -> Jet {
    let one = Jet::constant(int(1));
    let parameter = Jet::parameter();
    match name {
        "exponential_interval" => {
            let x = Jet::monomial(1, int(1));
            let polynomial = Jet::monomial(2, int(1))
                .add(&x.scale(&int(-4)))
                .add(&Jet::constant(int(6)));
            x.exp()
                .mul(&polynomial)
                .add(&Jet::constant(int(-6)))
                .add(&x.scale(&int(-2)))
                .add(&parameter.mul(&Jet::monomial(2, -int(1) / int(2))))
        }
        "polynomial" => Jet::monomial(8, int(1) / int(56))
            .add(&parameter.mul(&Jet::monomial(2, -int(1) / int(2)))),
        "cosh" => {
            let x = Jet::monomial(1, int(1));
            x.exp()
                .add(&x.scale(&int(-1)).exp())
                .scale(&(int(1) / int(2)))
                .add(&one.scale(&int(-1)))
                .add(&one.add(&parameter).mul(&Jet::monomial(2, -int(1) / int(2))))
                .add(&Jet::monomial(4, -int(1) / int(24)))
        }
        "nested" => {
            let mut cosine = Jet::zero();
            for k in 0..=(ORDER / 2) {
                cosine.0[2 * k] =
                    Dual::constant(int(if k % 2 == 0 { 1 } else { -1 }) / factorial(2 * k));
            }
            one.add(&parameter)
                .mul(&cosine.add(&one.scale(&int(-1))).exp())
                .exp()
        }
        _ => unreachable!(),
    }
}

/// Squared normalized model: its balance equation reduces exactly to
/// b^(2m)=(2m+3)/3. Integrate the residual polynomial by its coefficients.
fn model_loss(m: usize) -> (F, F, F) {
    let b = (int((2 * m + 3) as i64) / int(3)).pow(&(int(1) / int((2 * m) as i64)));
    let at_b = b.powi((2 * m + 2) as i32) - int((m + 1) as i64) * b.powi(2);
    let coefficients = [
        (0usize, at_b.clone()),
        (2, int((m + 1) as i64)),
        (2 * m + 2, int(-1)),
    ];
    let mut loss = int(0);
    for (i, a) in &coefficients {
        for (j, c) in &coefficients {
            loss = loss + int(2) * a * c * b.powi((i + j + 1) as i32) / int((i + j + 1) as i64);
        }
    }
    let balance = &b * &at_b - b.powi((2 * m + 3) as i32) / int((2 * m + 3) as i64)
        + int((m + 1) as i64) * b.powi(3) / int(3);
    (b, loss, balance)
}

pub fn run() -> Result<()> {
    hp::set_precision(70);
    let tolerance = f("1e-60");
    let e = int(1).exp();
    let mut rows = Vec::<Value>::new();
    for (name, m, kappa_expected, lambda_expected) in [
        ("polynomial", 3usize, int(1), int(1)),
        ("cosh", 2usize, int(1), int(1) / int(24)),
        ("nested", 1usize, e.clone(), int(3) * &e),
        ("exponential_interval", 1usize, int(1), int(1)),
    ] {
        let target = target_jet(name);
        let q = if name == "nested" {
            target.derivative2().add(&target)
        } else {
            target.derivative2()
        };
        let kappa = -&q.0[0].dt;
        let lambda = q.0[2 * m].value.clone();
        ensure!(
            q.0[0].value.abs() < tolerance,
            "{name}: q(0,0) does not vanish"
        );
        ensure!(
            (&kappa - &kappa_expected).abs() < tolerance,
            "{name}: parameter derivative mismatch"
        );
        ensure!(
            (&lambda - &lambda_expected).abs() < tolerance,
            "{name}: contact order coefficient mismatch"
        );
        let mut lower = Vec::new();
        for j in 1..2 * m {
            let derivative = &q.0[j].value * factorial(j);
            ensure!(
                derivative.abs() < tolerance,
                "{name}: derivative order {j} does not vanish"
            );
            lower.push(json!({"order":j,"value":derivative.decimal()}));
        }
        let sigma =
            (int((2 * m + 1) as i64) * &kappa / &lambda).pow(&(int(1) / int((2 * m) as i64)));
        let alpha = &kappa * sigma.powi(2) / int((2 * (m + 1)) as i64);
        let expected = match name {
            "polynomial" => int(7).pow(&(int(5) / int(6))) / int(64),
            "cosh" => int(10) / int(3) * int(120).pow(&f("0.25")),
            "nested" => e.powi(2) / int(16),
            "exponential_interval" => int(9) * int(3).sqrt() / int(16),
            _ => unreachable!(),
        };
        let scale = alpha.powi(2) * &sigma;
        ensure!(
            (&scale - &expected).abs() < tolerance,
            "{name}: squared loss scale mismatch"
        );
        let (model_b, model_e, balance) = model_loss(m);
        ensure!(balance.abs() < tolerance, "{name}: model balance mismatch");
        let coefficient = &scale * &model_e;
        if name == "exponential_interval" {
            ensure!(
                (&coefficient - int(80) * int(5).sqrt() / int(567)).abs() < tolerance,
                "exponential interval leading coefficient mismatch"
            );
        }
        let mut row = json!({"target":name,"m":m,"kappa":kappa.decimal(),"lambda":lambda.decimal(),
            "squared_loss_exponent":(int(2)+int(5)/int((2*m) as i64)).decimal(),
            "sigma":sigma.decimal(),"alpha":alpha.decimal(),"squared_loss_scale":scale.decimal(),
            "model_b_m2":model_b.decimal(),"model_E_m2":model_e.decimal(),
            "model_balance_residual":balance.decimal(),"full_leading_coefficient":coefficient.decimal(),
            "scale_identity_residual":(&scale-&expected).decimal(),
            "q_at_contact":q.0[0].value.decimal(),"lower_derivatives":lower,
            "derivative_order":2*m,"derivative_value":(&lambda*factorial(2*m)).decimal(),
            "scale_factor_check":"PASS"});
        if name == "nested" {
            ensure!((&sigma - int(1)).abs() < tolerance, "nested sigma mismatch");
            let scale3 = alpha.powi(3) * &sigma;
            let scale15 = alpha.pow(&f("1.5")) * &sigma;
            ensure!(
                (&scale3 - e.powi(3) / int(64)).abs() < tolerance,
                "nested p=3 scale mismatch"
            );
            ensure!(
                (&scale15 - e.pow(&f("1.5")) / int(8)).abs() < tolerance,
                "nested p=3/2 scale mismatch"
            );
            row["other_losses"] = json!([
                {"p":"3","exponent":(int(3)+int(7)/int(2)).decimal(),"scale":scale3.decimal()},
                {"p":"1.5","exponent":(f("1.5")+int(4)/int(2)).decimal(),"scale":scale15.decimal()}
            ]);
        }
        rows.push(row);
    }
    let mut paper_rows = vec![rows[3].clone(), rows[0].clone(), rows[1].clone()];
    paper_rows[0]["domain"] = json!([-2, 2]);
    paper_rows[1]["domain"] = json!([-1, 1]);
    paper_rows[2]["domain"] = json!([-1, 1]);
    write_output(
        "table3",
        "checks",
        &json!({"status":"PASS","precision_decimal_digits":70,
        "working_precision_bits":hp::precision_bits(),"checks":rows,"table3_rows":paper_rows,
        "method":"Taylor coefficients through x^8 with first-order automatic differentiation in t",
        "scope":"Derivative and algebraic checks; numerical arithmetic alone does not establish global positivity"}),
    )
}
