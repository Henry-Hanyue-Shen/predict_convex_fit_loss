//! Sparse periodic piecewise-sine QPs for all 70 archived parameter/grid cases.
//! The solver receives target values, derivatives and mesh data only.

use crate::angular::Family;
use crate::io::write_output;
use anyhow::{ensure, Result};
use clarabel::algebra::CscMatrix;
use clarabel::solver::*;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::time::Instant;

#[derive(Clone, Copy)]
struct Case {
    family: Family,
    t: f64,
    n: usize,
    batch: &'static str,
    factor: Option<f64>,
    historical_status: &'static str,
}

/// Historical *inputs* and observed statuses are kept separately from the
/// freshly computed solution. A changed status is reported, never overwritten.
fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for t in [0.1, 0.05, 0.02, 0.01] {
        for n in [256, 512, 1024, 2048, 4096, 8192] {
            let reduced = (t == 0.02 && n >= 4096) || (t == 0.01 && n >= 2048);
            out.push(Case {
                family: Family::Cosine,
                t,
                n,
                batch: if n <= 2048 { "representative" } else { "fine" },
                factor: None,
                historical_status: if reduced { "AlmostSolved" } else { "Solved" },
            });
        }
    }
    for n in [512, 1024, 2048, 4096] {
        out.push(Case {
            family: Family::Cosine,
            t: 0.023559016998717579,
            n,
            batch: "budget",
            factor: Some(1.),
            historical_status: if n == 4096 { "AlmostSolved" } else { "Solved" },
        });
    }
    for t in [0.005, 0.002, 0.001] {
        for n in [256, 512, 1024, 2048] {
            let status = if t == 0.001 || (t == 0.002 && (n == 512 || n == 1024)) {
                "DualInfeasible"
            } else if t == 0.002 && n == 2048 {
                "AlmostSolved"
            } else {
                "Solved"
            };
            out.push(Case {
                family: Family::Cosine,
                t,
                n,
                batch: "small_t",
                factor: None,
                historical_status: status,
            });
        }
    }
    // These are the actual binary64 command-line inputs, including original
    // decimal argument rounding, not freshly rounded law predictions.
    let data = [
        (
            Family::Nested,
            [
                0.0692509997742448,
                0.0346254998871224,
                0.0173127499435612,
                0.0086563749717806,
            ],
            [
                "Solved",
                "Solved",
                "Solved",
                "AlmostSolved",
                "Solved",
                "Solved",
                "AlmostSolved",
                "Solved",
                "AlmostSolved",
                "AlmostSolved",
            ],
        ),
        (
            Family::Fourfold,
            [
                0.009124577093334,
                0.004562288546667,
                0.0022811442733335,
                0.00114057213666675,
            ],
            [
                "Solved",
                "Solved",
                "Solved",
                "Solved",
                "Solved",
                "Solved",
                "AlmostSolved",
                "AlmostSolved",
                "AlmostSolved",
                "AlmostSolved",
            ],
        ),
        (
            Family::Twoharmonic,
            [
                0.00250325885536813,
                0.00125162942768407,
                0.000625814713842033,
                0.000312907356921017,
            ],
            [
                "AlmostSolved",
                "Solved",
                "Solved",
                "Solved",
                "Solved",
                "AlmostSolved",
                "AlmostSolved",
                "Solved",
                "AlmostSolved",
                "AlmostSolved",
            ],
        ),
    ];
    for (family, ts, statuses) in data {
        let mut j = 0;
        for (i, t) in ts.into_iter().enumerate() {
            let ns: &[usize] = if i < 2 {
                &[2048, 4096]
            } else {
                &[2048, 4096, 8192]
            };
            for &n in ns {
                out.push(Case {
                    family,
                    t,
                    n,
                    batch: if i == 1 {
                        "budget"
                    } else if n == 8192 {
                        "fine"
                    } else {
                        "primary"
                    },
                    factor: Some([2., 1., 0.5, 0.25][i]),
                    historical_status: statuses[j],
                });
                j += 1;
            }
        }
    }
    out
}

fn trig_terms(fam: Family, t: f64) -> Vec<(f64, f64)> {
    match fam {
        Family::Fourfold => vec![(4., 1. / 15. + t)],
        Family::Twoharmonic => vec![(6., 0.01), (12., 1. / 220. + t)],
        _ => Vec::new(),
    }
}
fn stable_base_c(fam: Family, t: f64, theta: f64, delta: f64, base: f64) -> f64 {
    let eta = 4. * (delta / 2.).sin().powi(2);
    match fam {
        Family::Cosine => {
            let u = -2. * (1. + t) * theta.cos() * (delta / 2.).sin().powi(2);
            let v = (1. + t) * theta.sin() * delta.sin();
            base * (2. * u.exp_m1() + 4. * u.exp() * (v / 2.).sinh().powi(2) + eta)
        }
        Family::Nested => {
            let b = (1. + t) * (theta.cos() - 1.).exp();
            let u = -2. * theta.cos() * (delta / 2.).sin().powi(2);
            let v = theta.sin() * delta.sin();
            let even = b * (u.exp_m1() + 2. * u.exp() * (v / 2.).sinh().powi(2));
            let odd = b * u.exp() * v.sinh();
            base * (2. * even.exp_m1() + 4. * even.exp() * (odd / 2.).sinh().powi(2) + eta)
        }
        _ => {
            eta + trig_terms(fam, t)
                .iter()
                .map(|(k, a)| {
                    -4. * a
                        * ((k + 1.) * delta / 2.).sin()
                        * ((k - 1.) * delta / 2.).sin()
                        * (k * theta).cos()
                })
                .sum::<f64>()
        }
    }
}
fn stable_c(y: &[f64], delta: f64) -> Vec<f64> {
    let n = y.len();
    let eta = 4. * (delta / 2.).sin().powi(2);
    (0..n)
        .map(|i| (y[(i + n - 1) % n] - y[i]) + (y[(i + 1) % n] - y[i]) + eta * y[i])
        .collect()
}

struct Mesh {
    delta: f64,
    theta: Vec<f64>,
    base: Vec<f64>,
    w: Vec<f64>,
    left: Vec<f64>,
    right: Vec<f64>,
    fq: Vec<f64>,
    r0: Vec<f64>,
    order: usize,
}
fn mesh(fam: Family, t: f64, n: usize, order: usize) -> Mesh {
    let delta = 2. * std::f64::consts::PI / n as f64;
    let theta: Vec<_> = (0..n)
        .map(|i| -std::f64::consts::PI + delta * i as f64)
        .collect();
    let base: Vec<_> = theta.iter().map(|x| fam.target64(t, *x)).collect();
    let (g, wg) = crate::quadrature::gauss_legendre(order);
    let x: Vec<_> = g.iter().map(|g| delta * (g + 1.) / 2.).collect();
    let w: Vec<_> = wg.iter().map(|w| delta * w / 2.).collect();
    let left: Vec<_> = x.iter().map(|x| (delta - x).sin() / delta.sin()).collect();
    let right: Vec<_> = x.iter().map(|x| x.sin() / delta.sin()).collect();
    let mut fq = vec![0.; n * order];
    let mut r0 = vec![0.; n * order];
    let terms = trig_terms(fam, t);
    for (i, th) in theta.iter().enumerate() {
        for j in 0..order {
            let x = x[j];
            let l = left[j];
            let r = right[j];
            let thq = th + x;
            let target = fam.target64(t, thq);
            let part = 2. * (x / 2.).sin() * ((delta - x) / 2.).sin() / (delta / 2.).cos();
            let cosleft = 2. * (th + x / 2.).sin() * (x / 2.).sin();
            let cosright = -2. * (th + (delta + x) / 2.).sin() * ((delta - x) / 2.).sin();
            let residual = match fam {
                Family::Cosine => {
                    target
                        * (l * ((1. + t) * cosleft).exp_m1()
                            + r * ((1. + t) * cosright).exp_m1()
                            + part)
                }
                Family::Nested => {
                    let bq = (1. + t) * (thq.cos() - 1.).exp();
                    target
                        * (l * (bq * cosleft.exp_m1()).exp_m1()
                            + r * (bq * cosright.exp_m1()).exp_m1()
                            + part)
                }
                _ => {
                    let mut total = target * part;
                    for (k, a) in &terms {
                        let dl = 2. * (k * (th + x / 2.)).sin() * (k * x / 2.).sin();
                        let dr = -2.
                            * (k * (th + (delta + x) / 2.)).sin()
                            * (k * (delta - x) / 2.).sin();
                        total += a * (l * dl + r * dr);
                    }
                    total
                }
            };
            fq[i * order + j] = target;
            r0[i * order + j] = residual;
        }
    }
    Mesh {
        delta,
        theta,
        base,
        w,
        left,
        right,
        fq,
        r0,
        order,
    }
}

fn loss(fam: Family, t: f64, n: usize, correction: &[f64], order: usize) -> (f64, f64, f64) {
    let m = mesh(fam, t, n, order);
    let mut stable = 0.;
    let mut direct = 0.;
    let mut difference = 0_f64;
    for i in 0..n {
        let next = (i + 1) % n;
        for j in 0..order {
            let r = m.r0[i * order + j] + m.left[j] * correction[i] + m.right[j] * correction[next];
            let rd = m.left[j] * (m.base[i] + correction[i])
                + m.right[j] * (m.base[next] + correction[next])
                - m.fq[i * order + j];
            stable += m.w[j] * r * r;
            direct += m.w[j] * rd * rd;
            difference = difference.max((r - rd).abs());
        }
    }
    (stable, direct, difference)
}
fn mv(a: &CscMatrix<f64>, x: &[f64]) -> Vec<f64> {
    let mut out = vec![0.; a.m];
    for col in 0..a.n {
        for k in a.colptr[col]..a.colptr[col + 1] {
            out[a.rowval[k]] += a.nzval[k] * x[col];
        }
    }
    out
}
fn mtv(a: &CscMatrix<f64>, x: &[f64]) -> Vec<f64> {
    (0..a.n)
        .map(|col| {
            (a.colptr[col]..a.colptr[col + 1])
                .map(|k| a.nzval[k] * x[a.rowval[k]])
                .sum()
        })
        .collect()
}
fn min(v: &[f64]) -> f64 {
    v.iter().copied().fold(f64::INFINITY, f64::min)
}
fn maxabs(v: &[f64]) -> f64 {
    v.iter().map(|x| x.abs()).fold(0_f64, f64::max)
}
fn maximum(v: &[f64]) -> f64 {
    v.iter().copied().fold(f64::NEG_INFINITY, f64::max)
}
fn relative(a: f64, b: f64) -> Value {
    if a.is_finite() && b.is_finite() && b != 0. {
        json!(a / b)
    } else {
        Value::Null
    }
}

fn solve(case: &Case) -> Result<Value> {
    let start = Instant::now();
    let Case {
        family: fam, t, n, ..
    } = *case;
    let m = mesh(fam, t, n, 16);
    let delta = m.delta;
    let delta2 = delta * delta;
    let curvature: Vec<_> = m.theta.iter().map(|x| fam.curvature64(t, *x)).collect();
    let deficit = 0_f64.max(-min(&curvature));
    let curvature_range = 1_f64.max(maximum(&curvature) - min(&curvature));
    let scale = if fam == Family::Cosine {
        t * t
    } else {
        (t * t).max(deficit * deficit / curvature_range)
    };
    let mdiag: f64 = (0..m.order)
        .map(|j| m.w[j] * (m.left[j].powi(2) + m.right[j].powi(2)))
        .sum();
    let moff: f64 = (0..m.order).map(|j| m.w[j] * m.left[j] * m.right[j]).sum();
    let mut pi = Vec::with_capacity(3 * n);
    let mut pj = Vec::with_capacity(3 * n);
    let mut pv = Vec::with_capacity(3 * n);
    let mut ai = Vec::with_capacity(4 * n);
    let mut aj = Vec::with_capacity(4 * n);
    let mut av = Vec::with_capacity(4 * n);
    let mut q = vec![0.; n];
    let mut b = vec![0.; 2 * n];
    let mut cbase = vec![0.; n];
    for i in 0..n {
        for (j, v) in [
            (i, 2. * mdiag),
            ((i + 1) % n, 2. * moff),
            ((i + n - 1) % n, 2. * moff),
        ] {
            pi.push(i);
            pj.push(j);
            pv.push(v);
        }
        for (row, col, val) in [
            (i, i, -1.),
            (n + i, i, 2. * delta.cos() / delta2),
            (n + i, (i + 1) % n, -1. / delta2),
            (n + i, (i + n - 1) % n, -1. / delta2),
        ] {
            ai.push(row);
            aj.push(col);
            av.push(val);
        }
        for j in 0..16 {
            let r = m.r0[i * 16 + j] / scale;
            q[i] += 2. * m.w[j] * m.left[j] * r;
            q[(i + 1) % n] += 2. * m.w[j] * m.right[j] * r;
        }
        cbase[i] = stable_base_c(fam, t, m.theta[i], delta, m.base[i]);
        b[i] = m.base[i] / scale;
        b[n + i] = cbase[i] / (scale * delta2);
    }
    let pfull = CscMatrix::new_from_triplets(n, n, pi, pj, pv);
    let p = pfull.to_triu();
    let a = CscMatrix::new_from_triplets(2 * n, n, ai, aj, av);
    ensure!(
        p.check_format().is_ok() && a.check_format().is_ok(),
        "invalid angular CSC matrices"
    );
    let settings = DefaultSettings {
        verbose: false,
        max_iter: 10000,
        time_limit: 60.,
        tol_gap_abs: 1e-12,
        tol_gap_rel: 1e-12,
        tol_feas: 1e-12,
        static_regularization_constant: 1e-12,
        iterative_refinement_abstol: 1e-13,
        iterative_refinement_reltol: 1e-13,
        ..DefaultSettings::default()
    };
    let cones = [NonnegativeConeT(2 * n)];
    let mut solver = DefaultSolver::new(&p, &q, &a, &b, &cones, settings)
        .map_err(|e| anyhow::anyhow!("angular QP setup: {e}"))?;
    solver.solve();
    let sol = &solver.solution;
    let z = &sol.x;
    let dual = &sol.z;
    ensure!(
        z.len() == n && dual.len() == 2 * n && sol.s.len() == 2 * n,
        "unexpected angular solver output dimensions"
    );
    let status = format!("{:?}", sol.status);
    let accepted = status == "Solved" || status == "AlmostSolved";
    let correction: Vec<_> = z.iter().map(|z| scale * z).collect();
    let y: Vec<_> = m
        .base
        .iter()
        .zip(&correction)
        .map(|(base, c)| base + c)
        .collect();
    let stored: Vec<_> = y.iter().zip(&m.base).map(|(y, b)| y - b).collect();
    let raw16 = loss(fam, t, n, &correction, 16);
    let raw32 = loss(fam, t, n, &correction, 32);
    let raw64 = loss(fam, t, n, &correction, 64);
    let stored_loss = loss(fam, t, n, &stored, 64);
    let cz = stable_c(z, delta);
    let intended: Vec<_> = cbase
        .iter()
        .zip(&cz)
        .map(|(base, c)| base + scale * c)
        .collect();
    let nodes_c = stable_c(&y, delta);
    let eta = 4. * (delta / 2.).sin().powi(2);
    let required = 0_f64.max(-min(&nodes_c) / eta).max(-min(&y));
    let margin = 8. * f64::EPSILON * 1_f64.max(maxabs(&y)) / eta;
    let node_lift = required + margin;
    let lifted_y: Vec<_> = y.iter().map(|y| y + node_lift).collect();
    let lifted_correction: Vec<_> = lifted_y.iter().zip(&m.base).map(|(y, b)| y - b).collect();
    let lifted = loss(fam, t, n, &lifted_correction, 64);
    let lifted_c = stable_c(&lifted_y, delta);
    // Preserve the first experiment's intended-correction lift protocol too.
    let original_lift =
        0_f64.max(-min(&intended) / eta).max(-min(&y)) + 32. * f64::EPSILON * 1_f64.max(maxabs(&y));
    let original_corrected: Vec<_> = correction.iter().map(|c| c + original_lift).collect();
    let original_repaired = loss(fam, t, n, &original_corrected, 64);
    let az = mv(&a, z);
    let pz = mv(&pfull, z);
    let atd = mtv(&a, dual);
    let slack: Vec<_> = b.iter().zip(&az).map(|(b, az)| b - az).collect();
    let stationarity: Vec<_> = (0..n).map(|i| pz[i] + q[i] + atd[i]).collect();
    let primal_equation: Vec<_> = (0..2 * n).map(|i| az[i] + sol.s[i] - b[i]).collect();
    let complementarity: Vec<_> = dual.iter().zip(&slack).map(|(d, s)| d * s).collect();
    let finite = z.iter().chain(dual).all(|x| x.is_finite()) && raw64.0.is_finite();
    let accepted = accepted && finite;
    let wall_seconds = start.elapsed().as_secs_f64();
    let tag = format!("qp_{}_t{:.17e}_n{}", fam.name(), t, n)
        .replace('.', "p")
        .replace('+', "");
    write_output(
        "angular",
        &format!("{tag}_nodes"),
        &json!({"family":fam.name(),"t":t,"n":n,"status":status,
        "solver_returned_solution":accepted,"theta":m.theta,"target_nodes":m.base,"nodes":y,"scaled_correction":z,
        "lifted_nodes":lifted_y,"dual":dual,"solver_slack":sol.s}),
    )?;
    let mut rec = json!({
        "family":fam.name(),"t":t,"n":n,"delta":delta,"batch":case.batch,"factor":case.factor,
        "status":status,"historical_status":case.historical_status,"status_matches_historical":status==case.historical_status,
        "solver_returned_solution":accepted,"returned_iterate_finite":finite,
        "loss_interpretation":if accepted{"QP candidate loss"}else{"rejected raw returned iterate; excluded from fits"},
        "iterations":sol.iterations,"solve_seconds":sol.solve_time,"wall_seconds":wall_seconds,
        "variable_scale":scale,"scale_inputs":{"negative_curvature_amplitude":deficit,"curvature_range_at_nodes":curvature_range},
        "angular_loss":raw64.0,"unit_disk_loss":raw64.0/4.,"raw_angular_loss":raw64.0,"raw_disk_loss":raw64.0/4.,
        "stored_node_angular_loss":stored_loss.0,"stored_node_disk_loss":stored_loss.0/4.,
        "lifted_angular_loss":lifted.0,"lifted_disk_loss":lifted.0/4.,
        "node_lift":node_lift,"minimum_required_node_lift":required,"node_lift_rounding_margin":margin,
        "lift_relative_loss_change":relative(lifted.0-raw64.0,raw64.0),
        "gauss16_angular_loss":raw16.0,"gauss32_angular_loss":raw32.0,"gauss64_angular_loss":raw64.0,
        "gauss16_64_relative_difference":relative((raw16.0-raw64.0).abs(),raw64.0),
        "gauss32_64_relative_difference":relative((raw32.0-raw64.0).abs(),raw64.0),
        "stable_direct_residual_max_difference":raw64.2,"direct_subtraction_disk_loss":raw64.1/4.,
        "direct_subtraction_32_loss":raw32.1,"stable_direct_residual_max_difference_32":raw32.2,
        "min_y":min(&y),"min_lifted_y":min(&lifted_y),"min_Cy_intended":min(&intended),
        "min_Cy_nodes":min(&nodes_c),"min_Cy_lifted_nodes":min(&lifted_c),
        "lifted_node_feasible":finite&&min(&lifted_y)>=0.&&min(&lifted_c)>=0.,
        "historical_lift_numerically_feasible":finite&&if fam==Family::Cosine {
            min(&intended)+eta*original_lift>=0.&&min(&y)+original_lift>=0.
        }else{min(&lifted_y)>=0.&&min(&lifted_c)>=0.},
        "curvature_violation_relative_to_t2":0_f64.max(-min(&intended))/delta2/(t*t),
        "node_curvature_violation_relative_to_t2":0_f64.max(-min(&nodes_c))/delta2/(t*t),
        "scaled_stationarity_residual_inf":maxabs(&stationarity),
        "scaled_stationarity_relative":maxabs(&stationarity)/(1.+maxabs(&pz)+maxabs(&q)+maxabs(&atd)),
        "scaled_primal_inequality_violation_inf":0_f64.max(-min(&slack)),
        "scaled_primal_equation_residual_inf":maxabs(&primal_equation),
        "dual_nonnegativity_violation":0_f64.max(-min(dual)),
        "scaled_complementarity_sum":complementarity.iter().sum::<f64>(),"scaled_complementarity_inf":maxabs(&complementarity),
        "physical_objective_gap_reported":(sol.obj_val-sol.obj_val_dual)*scale*scale,
        "solver_r_prim":sol.r_prim,"solver_r_dual":sol.r_dual,
        "solver_obj_val_without_constant":sol.obj_val,"solver_obj_val_dual_without_constant":sol.obj_val_dual,
        "variable_max_abs":maxabs(z),"nodes_output":format!("{tag}_nodes.json")
    });
    if fam == Family::Cosine {
        rec["min_Cy_stable"] = json!(min(&intended));
        rec["min_Cy_over_delta2"] = json!(min(&intended) / delta2);
        rec["feasibility_constant_lift"] = json!(original_lift);
        rec["lifted_feasible_candidate_angular_loss"] = json!(original_repaired.0);
        rec["lifted_candidate_relative_loss_change"] =
            relative(original_repaired.0 - raw64.0, raw64.0);
        rec["historical_lift_protocol"] =
            json!("intended correction plus constant; 32 eps max(1,maxabs(y)) margin");
    } else {
        rec["historical_lift_protocol"] =
            json!("stored node correction plus 8 eps max(1,maxabs(y))/eta margin");
    }
    // Predictions enter only now, after the solver and residual integration.
    let prediction = fam.coefficient64() * t.powf(4.5);
    rec["posthoc_predicted_disk_loss"] = json!(prediction);
    rec["posthoc_raw_prediction_ratio"] = relative(raw64.0 / 4., prediction);
    rec["posthoc_lifted_prediction_ratio"] = relative(lifted.0 / 4., prediction);
    if case.batch == "budget" {
        rec["loss_over_budget"] = if accepted {
            relative(raw64.0 / 4., 1e-8)
        } else {
            Value::Null
        };
    }
    write_output("angular", &tag, &rec)?;
    Ok(rec)
}

fn valid(row: &Value) -> bool {
    row["solver_returned_solution"].as_bool() == Some(true)
}
fn number(row: &Value, key: &str) -> f64 {
    row[key].as_f64().unwrap_or(f64::NAN)
}

fn postprocess(records: &[Value]) -> Value {
    let mut selected = Vec::new();
    let mut mesh_rows = Vec::new();
    let mut exponents = Vec::new();
    for family in [
        Family::Cosine,
        Family::Nested,
        Family::Fourfold,
        Family::Twoharmonic,
    ] {
        let mut ts: Vec<f64> = records
            .iter()
            .filter(|r| r["family"] == family.name())
            .map(|r| number(r, "t"))
            .collect();
        ts.sort_by(|a, b| b.total_cmp(a));
        ts.dedup();
        let mut family_best = Vec::new();
        for t in ts {
            let mut group: Vec<_> = records
                .iter()
                .filter(|r| r["family"] == family.name() && number(r, "t") == t && valid(r))
                .collect();
            group.sort_by_key(|r| r["n"].as_u64().unwrap());
            if group.is_empty() {
                continue;
            }
            let best = group[group.len() - 1];
            let mut row = best.clone();
            let mut mesh = json!({"family":family.name(),"t":t,"factor":best["factor"],"fine_n":best["n"],
                "coarse_n":Value::Null,"last_mesh_relative_change":Value::Null,"observed_mesh_order":Value::Null,
                "richardson_remaining_relative_estimate":Value::Null,"estimate_is_empirical":true});
            if group.len() >= 2 {
                let prev = group[group.len() - 2];
                mesh["coarse_n"] = prev["n"].clone();
                mesh["last_mesh_relative_change"] = relative(
                    number(prev, "raw_disk_loss") - number(best, "raw_disk_loss"),
                    number(best, "raw_disk_loss"),
                );
            }
            if group.len() >= 3 {
                let a = group[group.len() - 3];
                let b = group[group.len() - 2];
                let c = best;
                let d1 = number(a, "raw_disk_loss") - number(b, "raw_disk_loss");
                let d2 = number(b, "raw_disk_loss") - number(c, "raw_disk_loss");
                let n1 = number(b, "n") / number(a, "n");
                let n2 = number(c, "n") / number(b, "n");
                if d1 > d2 && d2 > 0. && n1 == 2. && n2 == 2. {
                    let order = (d1 / d2).log2();
                    mesh["observed_mesh_order"] = json!(order);
                    mesh["richardson_remaining_relative_estimate"] =
                        json!(d2 / (2_f64.powf(order) - 1.) / number(c, "raw_disk_loss"));
                }
            }
            row["mesh_comparison"] = mesh.clone();
            selected.push(row);
            mesh_rows.push(mesh);
            if family != Family::Cosine || [0.1, 0.05, 0.02, 0.01].contains(&t) {
                family_best.push(best);
            }
        }
        for pair in family_best.windows(2) {
            let a = pair[0];
            let b = pair[1];
            exponents.push(json!({"family":family.name(),"t_high":a["t"],"t_low":b["t"],
                "raw_observed_exponent":(number(a,"raw_disk_loss")/number(b,"raw_disk_loss")).ln()/(number(a,"t")/number(b,"t")).ln(),
                "lifted_observed_exponent":(number(a,"lifted_disk_loss")/number(b,"lifted_disk_loss")).ln()/(number(a,"t")/number(b,"t")).ln()}));
        }
    }
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut historical: BTreeMap<String, usize> = BTreeMap::new();
    for r in records {
        *counts
            .entry(r["status"].as_str().unwrap().into())
            .or_default() += 1;
        *historical
            .entry(r["historical_status"].as_str().unwrap().into())
            .or_default() += 1;
    }
    let failed: Vec<_> = records.iter().filter(|r| !valid(r)).cloned().collect();
    let historical_failures:Vec<_>=records.iter().filter(|r|r["historical_status"]=="DualInfeasible").map(|r|json!({
        "family":r["family"],"t":r["t"],"n":r["n"],"historical_status":r["historical_status"],"rerun_status":r["status"],
        "rerun_accepted":r["solver_returned_solution"]})).collect();
    let mut budget_changes = Map::new();
    let mut max_budget_change = 0_f64;
    for fam in [
        Family::Cosine,
        Family::Nested,
        Family::Fourfold,
        Family::Twoharmonic,
    ] {
        let find = |n: u64| {
            records.iter().find(|r| {
                r["family"] == fam.name() && r["batch"] == "budget" && r["n"] == n && valid(r)
            })
        };
        if let (Some(a), Some(b)) = (find(2048), find(4096)) {
            let change = (number(a, "raw_disk_loss") / number(b, "raw_disk_loss") - 1.).abs();
            max_budget_change = max_budget_change.max(change);
            budget_changes.insert(fam.name().into(), json!(change));
        }
    }
    json!({"selected_finest":selected,"mesh_comparisons":mesh_rows,"observed_exponents":exponents,
        "status_counts":counts,"historical_status_counts":historical,"failed_results":failed,
        "historically_failed_cases":historical_failures,"budget_2048_to_4096_relative_changes":budget_changes,
        "max_budget_2048_to_4096_relative_change":max_budget_change,
        "failed_results_policy":"Only finite Solved/AlmostSolved results enter selected fits, mesh comparisons or exponents."})
}

pub(crate) fn run() -> Result<Value> {
    let cases = cases();
    ensure!(
        cases.len() == 70,
        "angular source-case count differs from 70"
    );
    let mut results = Vec::new();
    for (i, case) in cases.iter().enumerate() {
        eprintln!(
            "angular QP {}/{}: {} t={:.17e} N={}",
            i + 1,
            cases.len(),
            case.family.name(),
            case.t,
            case.n
        );
        results.push(solve(case)?);
        // Checkpoint every case, including any rejected returned iterate.
        write_output(
            "angular",
            "qp_progress",
            &json!({"planned_cases":cases.len(),"completed_cases":results.len(),"results":results}),
        )?;
    }
    let report = json!({"metadata":{"solver":"Clarabel 0.11.1 direct sparse QP","number_of_cases":70,
        "basis":"periodic piecewise-sine interpolation on [-pi,pi]", "constraints":"y >= 0; y_prev+y_next-2 cos(delta)y >= 0",
        "objective":"integrated angular squared residual; unit-disk loss = angular loss / 4",
        "assembly_gauss_order":16,"residual_gauss_orders":[16,32,64],"solver_tolerances":{"gap_abs":1e-12,"gap_rel":1e-12,
            "feasibility":1e-12,"max_iterations":10000,"time_limit_seconds":60.,"static_regularization_constant":1e-12,
            "iterative_refinement_abstol":1e-13,"iterative_refinement_reltol":1e-13},
        "cosine_variable_scale":"t^2","added_family_scale":"max(t^2, curvature_deficit^2 / max(1, curvature_range))",
        "source_case_selection":"40 exponential cosine and 30 added-family cases; exact archived inputs; each case once",
        "evidence_status":"floating-point QP candidates and feasibility witness diagnostics",
        "uses_predictions_as_solver_inputs":false},"postprocessing":postprocess(&results),"results":results});
    write_output("angular", "qp_results", &report)?;
    Ok(report)
}
