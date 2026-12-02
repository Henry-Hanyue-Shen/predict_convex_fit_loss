//! Small arbitrary-precision arithmetic layer, backed by astro-float 0.9.6.
//!
//! Decimal inputs are parsed directly. Each thread has its own precision and
//! constants cache. The requested decimal precision receives 64 guard bits;
//! operations round to nearest, ties to even. This is floating-point arithmetic,
//! not outward-rounded interval arithmetic.

use anyhow::{bail, ensure, Result};
use astro_float::{BigFloat, Consts, Radix, RoundingMode};
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

thread_local! {
    static DIGITS: Cell<usize> = const { Cell::new(60) };
    static BITS: Cell<usize> = const { Cell::new(320) };
    static CONSTANTS: RefCell<Consts> = RefCell::new(Consts::new().expect("constants allocation"));
    static RULES: RefCell<HashMap<(usize, usize), (Vec<F>, Vec<F>)>> = RefCell::new(HashMap::new());
}
const RM: RoundingMode = RoundingMode::ToEven;

#[derive(Clone, Debug)]
pub struct F(BigFloat);

pub fn set_precision(decimal_digits: usize) {
    assert!(
        decimal_digits >= 16,
        "at least 16 decimal digits are required"
    );
    DIGITS.with(|p| p.set(decimal_digits));
    let requested_bits = (decimal_digits as f64 * std::f64::consts::LOG2_10).ceil() as usize + 64;
    BITS.with(|p| p.set(requested_bits.div_ceil(64) * 64));
}
pub fn precision() -> usize {
    DIGITS.with(Cell::get)
}
pub fn precision_bits() -> usize {
    BITS.with(Cell::get)
}
pub fn f(value: &str) -> F {
    let out = CONSTANTS.with(|c| {
        F(BigFloat::parse(
            value,
            Radix::Dec,
            precision_bits(),
            RM,
            &mut c.borrow_mut(),
        ))
    });
    assert!(out.is_finite(), "invalid finite decimal input: {value}");
    out
}
pub fn int(value: i64) -> F {
    F(BigFloat::from_i64(value, precision_bits()))
}
pub fn pi() -> F {
    CONSTANTS.with(|c| F(c.borrow_mut().pi(precision_bits(), RM)))
}

impl F {
    pub fn abs(&self) -> Self {
        F(self.0.abs())
    }
    pub fn sqrt(&self) -> Self {
        F(self.0.sqrt(precision_bits(), RM))
    }
    pub fn exp(&self) -> Self {
        CONSTANTS.with(|c| F(self.0.exp(precision_bits(), RM, &mut c.borrow_mut())))
    }
    pub fn sin(&self) -> Self {
        CONSTANTS.with(|c| F(self.0.sin(precision_bits(), RM, &mut c.borrow_mut())))
    }
    pub fn cos(&self) -> Self {
        CONSTANTS.with(|c| F(self.0.cos(precision_bits(), RM, &mut c.borrow_mut())))
    }
    pub fn ln(&self) -> Self {
        CONSTANTS.with(|c| F(self.0.ln(precision_bits(), RM, &mut c.borrow_mut())))
    }
    pub fn pow(&self, exponent: &F) -> Self {
        CONSTANTS.with(|c| {
            F(self
                .0
                .pow(&exponent.0, precision_bits(), RM, &mut c.borrow_mut()))
        })
    }
    pub fn powi(&self, exponent: i32) -> Self {
        let p = F(self
            .0
            .powi(exponent.unsigned_abs() as usize, precision_bits(), RM));
        if exponent < 0 {
            int(1) / p
        } else {
            p
        }
    }
    pub fn is_finite(&self) -> bool {
        !self.0.is_inf() && !self.0.is_nan()
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }
    /// Full working-precision decimal representation, including guard digits.
    pub fn decimal(&self) -> String {
        CONSTANTS.with(|c| {
            self.0
                .format(Radix::Dec, RM, &mut c.borrow_mut())
                .expect("decimal formatting")
        })
    }
    /// Only for diagnostics, coarse initialization, and binary64 comparisons.
    pub fn to_f64(&self) -> f64 {
        self.decimal().parse().expect("finite decimal conversion")
    }
}
impl fmt::Display for F {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.decimal())
    }
}
impl PartialEq for F {
    fn eq(&self, other: &Self) -> bool {
        self.0.cmp(&other.0) == Some(0)
    }
}
impl PartialOrd for F {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.0.cmp(&other.0).map(|v| v.cmp(&0))
    }
}
macro_rules! binary_operator {
    ($trait:ident, $method:ident) => {
        impl $trait<&F> for &F {
            type Output = F;
            fn $method(self, rhs: &F) -> F {
                F(self.0.$method(&rhs.0, precision_bits(), RM))
            }
        }
        impl $trait<F> for F {
            type Output = F;
            fn $method(self, rhs: F) -> F {
                (&self).$method(&rhs)
            }
        }
        impl $trait<&F> for F {
            type Output = F;
            fn $method(self, rhs: &F) -> F {
                (&self).$method(rhs)
            }
        }
        impl $trait<F> for &F {
            type Output = F;
            fn $method(self, rhs: F) -> F {
                self.$method(&rhs)
            }
        }
    };
}
binary_operator!(Add, add);
binary_operator!(Sub, sub);
binary_operator!(Mul, mul);
binary_operator!(Div, div);
impl Neg for &F {
    type Output = F;
    fn neg(self) -> F {
        F(BigFloat::neg(&self.0))
    }
}
impl Neg for F {
    type Output = F;
    fn neg(self) -> F {
        -&self
    }
}

fn legendre(n: usize, x: &F) -> (F, F) {
    let mut previous = int(1);
    let mut current = x.clone();
    for j in 2..=n {
        let next = (int((2 * j - 1) as i64) * x * &current - int((j - 1) as i64) * &previous)
            / int(j as i64);
        previous = current;
        current = next;
    }
    let derivative = int(n as i64) * (x * &current - &previous) / (x * x - int(1));
    (current, derivative)
}

/// Construct Gauss-Legendre nodes and weights at the current precision.
/// Binary64 is used only for initial root guesses, followed by full-precision
/// Newton refinement; neither final nodes nor weights come from binary64.
pub fn gauss_legendre(n: usize) -> (Vec<F>, Vec<F>) {
    assert!(n >= 2);
    let key = (precision_bits(), n);
    if let Some(rule) = RULES.with(|r| r.borrow().get(&key).cloned()) {
        return rule;
    }
    let mut nodes = vec![int(0); n];
    let mut weights = vec![int(0); n];
    let tol = f(&format!("1e-{}", precision() + 8));
    for i in 0..n.div_ceil(2) {
        let guess = (std::f64::consts::PI * ((i as f64) + 0.75) / ((n as f64) + 0.5)).cos();
        let mut x = f(&format!("{guess:.17e}"));
        let mut converged = false;
        for _ in 0..64 {
            let (pn, dpn) = legendre(n, &x);
            let step = pn / dpn;
            x = x - &step;
            if step.abs() < tol {
                converged = true;
                break;
            }
        }
        assert!(converged, "Gauss-Legendre root iteration did not converge");
        let (_, dpn) = legendre(n, &x);
        let weight = int(2) / ((int(1) - &x * &x) * dpn.powi(2));
        nodes[i] = -&x;
        nodes[n - 1 - i] = x;
        weights[i] = weight.clone();
        weights[n - 1 - i] = weight;
    }
    let out = (nodes, weights);
    RULES.with(|r| {
        r.borrow_mut().insert(key, out.clone());
    });
    out
}

pub fn integrate<Func: Fn(&F) -> F>(function: Func, a: &F, b: &F, n: usize) -> F {
    let (nodes, weights) = gauss_legendre(n);
    let middle = (a + b) / int(2);
    let half = (b - a) / int(2);
    let mut total = int(0);
    for (x, w) in nodes.iter().zip(&weights) {
        total = total + w * function(&(&middle + &half * x));
    }
    half * total
}

fn norm(a: &F, b: &F) -> F {
    let aa = a.abs();
    let bb = b.abs();
    if aa > bb {
        aa
    } else {
        bb
    }
}

/// Damped Newton in two variables with a centered numerical Jacobian.
/// A failed residual or step-size check is an error, never a successful row.
pub fn newton2<Func: Fn(&F, &F) -> (F, F)>(
    function: Func,
    mut x: F,
    mut y: F,
    tolerance: &F,
    max_iter: usize,
) -> Result<(F, F)> {
    let relative_h = f(&format!("1e-{}", precision() / 3));
    for _ in 0..max_iter {
        let (u, v) = function(&x, &y);
        ensure!(u.is_finite() && v.is_finite(), "nonfinite Newton residual");
        let residual = norm(&u, &v);
        if residual < *tolerance {
            return Ok((x, y));
        }
        let hx = &relative_h * (int(1) + x.abs());
        let hy = &relative_h * (int(1) + y.abs());
        let (xp, yp) = function(&(&x + &hx), &y);
        let (xm, ym) = function(&(&x - &hx), &y);
        let a = (xp - xm) / (int(2) * &hx);
        let c = (yp - ym) / (int(2) * &hx);
        let (xp, yp) = function(&x, &(&y + &hy));
        let (xm, ym) = function(&x, &(&y - &hy));
        let b = (xp - xm) / (int(2) * &hy);
        let d = (yp - ym) / (int(2) * &hy);
        let determinant = &a * &d - &b * &c;
        ensure!(
            determinant.is_finite() && !determinant.is_zero(),
            "singular Newton Jacobian"
        );
        let dx = (&d * &u - &b * &v) / &determinant;
        let dy = (&a * &v - &c * &u) / &determinant;
        let mut scale = int(1);
        let mut accepted = None;
        for _ in 0..30 {
            let nx = &x - &scale * &dx;
            let ny = &y - &scale * &dy;
            let (nu, nv) = function(&nx, &ny);
            if nu.is_finite() && nv.is_finite() && norm(&nu, &nv) < residual {
                accepted = Some((nx, ny));
                break;
            }
            scale = scale / int(2);
        }
        match accepted {
            Some((nx, ny)) => {
                x = nx;
                y = ny;
            }
            None => bail!("Newton backtracking stalled at residual {}", residual),
        }
    }
    bail!("Newton exceeded {max_iter} iterations")
}

/// Bracketed scalar root used when the sign change is known from the model.
pub fn bisect<Func: Fn(&F) -> F>(function: Func, mut lo: F, mut hi: F, tolerance: &F) -> Result<F> {
    let mut flo = function(&lo);
    let fhi = function(&hi);
    ensure!(
        flo.is_finite() && fhi.is_finite(),
        "nonfinite bracket residual"
    );
    if flo.is_zero() {
        return Ok(lo);
    }
    if fhi.is_zero() {
        return Ok(hi);
    }
    ensure!((&flo * &fhi) < int(0), "root is not bracketed");
    for _ in 0..(precision_bits() * 2) {
        let mid = (&lo + &hi) / int(2);
        let fm = function(&mid);
        ensure!(fm.is_finite(), "nonfinite bisection residual");
        if fm.is_zero() || (&hi - &lo).abs() < *tolerance {
            return Ok(mid);
        }
        if (&flo * &fm) < int(0) {
            hi = mid;
        } else {
            lo = mid;
            flo = fm;
        }
    }
    bail!("bisection iteration limit")
}
