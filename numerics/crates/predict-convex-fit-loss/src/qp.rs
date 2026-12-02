//! Section 4.2: piecewise-linear convex projection with exact mass matrix.
use crate::{model, quadrature::gauss_legendre};
use anyhow::{ensure, Result};
use clarabel::{algebra::CscMatrix, solver::*};
use serde_json::{json, Value};
use std::time::Instant;

struct Rule {
    r: Vec<f64>,
    w: Vec<f64>,
    c: Vec<f64>,
    e: Vec<f64>,
}
pub struct Grid {
    pub n: usize,
    pub x: Vec<f64>,
    dx: f64,
    c: Vec<f64>,
    e: Vec<f64>,
    quad: Vec<f64>,
    rules: Vec<(usize, Rule)>,
    p: CscMatrix<f64>,
    a: CscMatrix<f64>,
    pub tolerance: f64,
}
pub struct Fit {
    pub result: Value,
    pub raw_h: Vec<f64>,
    pub h: Vec<f64>,
    pub z: Vec<f64>,
}

/// Clarabel tolerance of the interval QPs. The paper's Section 4.2 value is
/// `1e-11`. `PCFL_INTERVAL_TOLERANCE` overrides it for sensitivity studies.
pub const PAPER_INTERVAL_TOLERANCE: f64 = 1e-11;
pub fn interval_tolerance() -> f64 {
    match std::env::var("PCFL_INTERVAL_TOLERANCE") {
        Ok(text) => match text.trim().parse::<f64>() {
            Ok(value) if value.is_finite() && value > 0.0 => value,
            _ => panic!("PCFL_INTERVAL_TOLERANCE must be a positive number, got {text:?}"),
        },
        Err(_) => PAPER_INTERVAL_TOLERANCE,
    }
}

impl Grid {
    pub fn new(n: usize) -> Self {
        assert!(n >= 3);
        let dx = 65.0 / (n - 1) as f64;
        let x: Vec<f64> = (0..n).map(|i| 10.0 + dx * i as f64).collect();
        let c = x.iter().map(|&x| model::cost(x)).collect();
        let e = x.iter().map(|&x| model::emission(x)).collect();
        let quad = x.iter().map(|x| (x - 42.5).powi(2)).collect();
        let mut pi = Vec::new();
        let mut pj = Vec::new();
        let mut pv = Vec::new();
        for i in 0..n {
            pi.push(i);
            pj.push(i);
            pv.push(if i == 0 || i == n - 1 {
                2.0 * dx / 3.0
            } else {
                4.0 * dx / 3.0
            });
            if i > 0 {
                pi.push(i - 1);
                pj.push(i);
                pv.push(dx / 3.0);
            }
        }
        let p = CscMatrix::new_from_triplets(n, n, pi, pj, pv);
        let mut ai = Vec::new();
        let mut aj = Vec::new();
        let mut av = Vec::new();
        for i in 0..n - 2 {
            for (j, v) in [(i, -1.0), (i + 1, 2.0), (i + 2, -1.0)] {
                ai.push(i);
                aj.push(j);
                av.push(v / (dx * dx));
            }
        }
        let a = CscMatrix::new_from_triplets(n - 2, n, ai, aj, av);
        let mut grid = Self {
            n,
            x,
            dx,
            c,
            e,
            quad,
            rules: Vec::new(),
            p,
            a,
            tolerance: interval_tolerance(),
        };
        grid.add_rule(16);
        grid.add_rule(32);
        grid
    }
    pub fn add_rule(&mut self, order: usize) {
        if self.rules.iter().any(|(n, _)| *n == order) {
            return;
        }
        let (z, w) = gauss_legendre(order);
        let r: Vec<_> = z.iter().map(|z| (z + 1.0) / 2.0).collect();
        let w = w.iter().map(|w| w * self.dx / 2.0).collect();
        let mut c = Vec::with_capacity((self.n - 1) * order);
        let mut e = Vec::with_capacity(c.capacity());
        for &left in &self.x[..self.n - 1] {
            for &r in &r {
                let point = left + self.dx * r;
                c.push(model::cost(point));
                e.push(model::emission(point));
            }
        }
        self.rules.push((order, Rule { r, w, c, e }));
    }
    pub fn loss(&self, h: &[f64], rho: f64, order: usize) -> f64 {
        let rule = &self
            .rules
            .iter()
            .find(|(n, _)| *n == order)
            .expect("quadrature rule prepared")
            .1;
        let mut loss = 0.0;
        for i in 0..self.n - 1 {
            for j in 0..order {
                let k = i * order + j;
                let r = rule.r[j];
                let residual = h[i] * (1.0 - r) + h[i + 1] * r - (rule.c[k] + rho * rule.e[k]);
                loss += residual * residual * rule.w[j];
            }
        }
        loss
    }
    fn curvature(&self, h: &[f64]) -> f64 {
        let v = 1.0 / (self.dx * self.dx);
        h.windows(3)
            .map(|w| v * w[0] - 2.0 * v * w[1] + v * w[2])
            .fold(f64::INFINITY, f64::min)
    }
    fn exact_node_curvature(&self, h: &[f64]) -> Result<f64> {
        ensure!(
            h.windows(2)
                .all(|w| w[0] > 0.0 && w[1] > 0.0 && w[1] <= 2.0 * w[0] && w[0] <= 2.0 * w[1]),
            "node subtraction preconditions fail"
        );
        let first: Vec<_> = h.windows(2).map(|w| w[1] - w[0]).collect();
        ensure!(
            first
                .windows(2)
                .all(|w| w[0] > 0.0 && w[1] > 0.0 && w[1] <= 2.0 * w[0] && w[0] <= 2.0 * w[1]),
            "slope subtraction preconditions fail"
        );
        Ok(first
            .windows(2)
            .map(|w| (w[1] - w[0]) / (self.dx * self.dx))
            .fold(f64::INFINITY, f64::min))
    }
    pub fn solve(&self, t: f64, rho: f64) -> Result<Fit> {
        ensure!(t > 0.0, "QP variable scaling requires positive t");
        let start = Instant::now();
        let f: Vec<_> = self
            .c
            .iter()
            .zip(&self.e)
            .map(|(c, e)| c + rho * e)
            .collect();
        let sc = t * t;
        let rule = &self.rules.iter().find(|(n, _)| *n == 16).unwrap().1;
        let mut rhs = vec![0.0; self.n];
        for i in 0..self.n - 1 {
            for j in 0..16 {
                let k = i * 16 + j;
                let r = rule.r[j];
                let base = f[i] * (1.0 - r) + f[i + 1] * r - (rule.c[k] + rho * rule.e[k]);
                rhs[i] += base * rule.w[j] * (1.0 - r);
                rhs[i + 1] += base * rule.w[j] * r;
            }
        }
        let v = 1.0 / (self.dx * self.dx);
        let b: Vec<_> = f
            .windows(3)
            .map(|w| (v * w[0] - 2.0 * v * w[1] + v * w[2]) / sc)
            .collect();
        let objective: Vec<_> = rhs.iter().map(|r| 2.0 * r / sc).collect();
        let assembled = Instant::now();
        let settings = DefaultSettings {
            verbose: false,
            tol_gap_abs: self.tolerance,
            tol_gap_rel: self.tolerance,
            tol_feas: self.tolerance,
            max_iter: 250,
            ..DefaultSettings::default()
        };
        let cones = [NonnegativeConeT(self.n - 2)];
        let mut solver = DefaultSolver::new(&self.p, &objective, &self.a, &b, &cones, settings)?;
        let setup = Instant::now();
        solver.solve();
        let solved = Instant::now();
        let sol = &solver.solution;
        ensure!(
            sol.x.len() == self.n && sol.x.iter().all(|v| v.is_finite()),
            "QP did not return finite node corrections: {:?}",
            sol.status
        );
        let z = sol.x.clone();
        let raw_h: Vec<_> = f.iter().zip(&z).map(|(f, z)| f + sc * z).collect();
        let pre_sparse = self.curvature(&raw_h);
        let pre_exact = self.exact_node_curvature(&raw_h)?;
        let quad = &self.quad;
        let original_lift = (-pre_sparse).max(0.0) / 2.0 + 1e-10;
        let mut lift = original_lift;
        let mut h: Vec<_> = raw_h
            .iter()
            .zip(quad)
            .map(|(raw, q)| raw + lift * q)
            .collect();
        let original_post_sparse = self.curvature(&h);
        let original_post_exact = self.exact_node_curvature(&h)?;
        let mut history = vec![
            json!({"lift":lift,"min_sparse":original_post_sparse,"min_exact":original_post_exact}),
        ];
        for _ in 0..8 {
            let sparse = self.curvature(&h);
            let exact = self.exact_node_curvature(&h)?;
            if sparse.min(exact) >= 0.0 {
                break;
            }
            let margin = 2.0 * f64::EPSILON * raw_h.iter().map(|x| x.abs()).fold(0.0, f64::max)
                / (self.dx * self.dx);
            lift += 0.0_f64.max(-sparse).max(-exact) / 2.0 + margin;
            h = raw_h
                .iter()
                .zip(quad)
                .map(|(raw, q)| raw + lift * q)
                .collect();
            history.push(json!({"lift":lift,"min_sparse":self.curvature(&h),"min_exact":self.exact_node_curvature(&h)?}));
        }
        let loss = self.loss(&h, rho, 32);
        let raw_loss = self.loss(&raw_h, rho, 32);
        let end = Instant::now();
        let post_sparse = self.curvature(&h);
        let post_exact = self.exact_node_curvature(&h)?;
        let result = json!({"t":t,"rho":rho,"n":self.n,"status":format!("{:?}",sol.status),"iterations":sol.iterations,
            "tolerance":self.tolerance,"primal_residual":sol.r_prim,"dual_residual":sol.r_dual,
            "objective_primal":sol.obj_val,"objective_dual":sol.obj_val_dual,"solver_reported_seconds":sol.solve_time,
            "raw_loss":raw_loss,"loss":loss,"lift_loss_change":loss-raw_loss,"quadratic_lift":lift,
            "original_one_shot_lift":original_lift,"minimum_curvature_before_lift":pre_sparse,
            "minimum_exact_node_curvature_before_lift":pre_exact,"minimum_curvature_after_lift":post_sparse,
            "minimum_exact_node_curvature_after_lift":post_exact,"original_one_shot_minimum_curvature":original_post_sparse,
            "original_one_shot_minimum_exact_curvature":original_post_exact,"lift_history":history,
            "maximum_lift_at_node":h.iter().zip(&raw_h).map(|(h,r)|(h-r).abs()).fold(0.0,f64::max),
            "post_lift_feasible":post_sparse.min(post_exact)>=0.0,
            "assembly_seconds":(assembled-start).as_secs_f64(),"setup_seconds":(setup-assembled).as_secs_f64(),
            "solve_seconds":(solved-setup).as_secs_f64(),"postfit_seconds":(end-solved).as_secs_f64(),"total_seconds":(end-start).as_secs_f64()});
        Ok(Fit {
            result,
            raw_h,
            h,
            z,
        })
    }
}
