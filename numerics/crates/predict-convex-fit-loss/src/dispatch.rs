//! Section 4.3: complete paired seven-unit dispatch experiment.
//! All incumbents and cross-polish starts are generated during this run.
#[allow(dead_code)]
mod kraft;
mod model;

use crate::io::{number, read_output, write_output};
use anyhow::{ensure, Context, Result};
use model::{Point, LO, SCALE};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::time::Instant;

const CASES: [f64; 8] = [-1., 0., 0.25, 0.5, 1., 2., 4., 8.];
const PRIMARY_CASES: [f64; 8] = [0., 0.25, 0.5, 1., 2., 4., 8., -1.];
const PRIMARY_SEEDS: [u32; 3] = [101, 202, 303];

#[derive(Clone, Deserialize)]
struct SobolRecord {
    phase: String,
    seed: u32,
    random_starts: usize,
    sobol_numerators: Vec<[u32; 9]>,
}
#[derive(Deserialize)]
struct SobolInputs {
    denominator: f64,
    records: Vec<SobolRecord>,
}

#[derive(Clone, Serialize)]
struct Run {
    region: usize,
    start: usize,
    initial_x: Point,
    x: Point,
    #[serde(rename = "C")]
    cost: f64,
    #[serde(rename = "R")]
    emission: f64,
    #[serde(rename = "J_original")]
    j_original: f64,
    #[serde(rename = "J_optimized")]
    j_optimized: f64,
    balance: [f64; 2],
    min_margin: f64,
    feasible: bool,
    solver_success: bool,
    status: i32,
    message: String,
    iterations: usize,
    nfev: usize,
}
#[derive(Clone, Serialize)]
struct Record {
    t: f64,
    rho: f64,
    variant: String,
    phase: String,
    seed: u32,
    nstarts_per_region: usize,
    best: Option<Run>,
    seconds: f64,
    feasible_runs: usize,
    runs: Vec<Run>,
}
impl Record {
    fn filename(&self) -> String {
        format!("t{}_{}_seed{}", self.t, self.variant, self.seed)
    }
    fn best(&self) -> Result<&Run> {
        self.best.as_ref().with_context(|| {
            format!(
                "no feasible incumbent in {}/{}",
                self.phase,
                self.filename()
            )
        })
    }
}

#[derive(Clone)]
struct Reference {
    rho_star: f64,
    p_star: f64,
    k: f64,
    patches: Vec<(f64, [f64; 2], f64)>,
}
impl Reference {
    fn load() -> Result<Self> {
        let path = crate::io::output_root().join("references/reference-results.json");
        if !path.exists() {
            crate::references::run()?;
        }
        let v = read_output("references", "reference-results")?;
        let mut patches = Vec::new();
        for row in v["rows"].as_array().context("missing reference rows")? {
            patches.push((
                number(&row["t"])?,
                [number(&row["left"])?, number(&row["right"])?],
                number(&row["reference_integrated_loss"])?,
            ));
        }
        Ok(Self {
            rho_star: number(&v["rho_star"])?,
            p_star: number(&v["P_star"])?,
            k: number(&v["K"])?,
            patches,
        })
    }
    fn patch(&self, t: f64) -> Result<Option<[f64; 2]>> {
        if t <= 0. {
            return Ok(None);
        }
        self.patches
            .iter()
            .find(|r| (r.0 - t).abs() < 1e-12)
            .map(|r| Some(r.1))
            .context("missing positive-t patch")
    }
    fn loss(&self, t: f64) -> Result<f64> {
        if t <= 0. {
            return Ok(0.);
        }
        self.patches
            .iter()
            .find(|r| (r.0 - t).abs() < 1e-12)
            .map(|r| r.2)
            .context("missing reference loss")
    }
    fn prediction(&self, t: f64) -> Result<Value> {
        let loss = self.k * t.max(0.).powf(4.5);
        Ok(
            json!({"t":t,"rho":self.rho_star-t,"law_loss":loss,"law_rmse":(loss/65.).sqrt(),
            "use_surrogate":loss<=0.0065,"patch":self.patch(t)?}),
        )
    }
}

fn unit_f(p: f64, rho: f64) -> f64 {
    25. + 2. * p
        + 0.008 * p * p
        + 100. * (0.042 * (p - 10.)).sin()
        + rho * (0.0004091 - 0.0005554 * p + 0.000649 * p * p + 0.0002 * (0.02857 * p).exp())
}
fn unit_df(p: f64, rho: f64) -> f64 {
    2. + 0.016 * p
        + 4.2 * (0.042 * (p - 10.)).cos()
        + rho * (-0.0005554 + 0.001298 * p + 0.0002 * 0.02857 * (0.02857 * p).exp())
}
fn correction(p: f64, rho: f64, ends: Option<[f64; 2]>) -> (f64, f64) {
    if let Some([l, r]) = ends {
        if l < p && p < r {
            let slope = (unit_f(r, rho) - unit_f(l, rho)) / (r - l);
            return (
                unit_f(l, rho) + (p - l) * slope - unit_f(p, rho),
                slope - unit_df(p, rho),
            );
        }
    }
    (0., 0.)
}
fn repaired_witness() -> Result<Point> {
    let root = crate::roots::brent(
        |p| {
            let mut x = model::WITNESS;
            x[3] = p;
            model::balances(&x)[0]
        },
        LO[3],
        model::HI[3],
        1e-12,
    )?;
    let mut x = model::WITNESS;
    x[3] = root.x;
    ensure!(
        model::balances(&x).iter().all(|z| z.abs() <= 1e-9),
        "witness repair residual"
    );
    Ok(x)
}

fn optimize(y0: Point, region: usize, rho: f64, ends: Option<[f64; 2]>) -> Run {
    let (a, b) = model::linear_region(region);
    let func = move |y: &[f64]| {
        let x = model::physical(y);
        (model::cost(&x) + rho * model::emission(&x) + correction(x[0], rho, ends).0) / 10000.
    };
    let mut constraints = Vec::with_capacity(10);
    for k in 0..2 {
        constraints.push(kraft::Constraint::Eq(Box::new(move |y: &[f64]| {
            model::balances(&model::physical(y))[k] / [600., 150.][k]
        })));
    }
    for k in 0..8 {
        constraints.push(kraft::Constraint::Ineq(Box::new(move |y: &[f64]| {
            let x = model::physical(y);
            (b[k] - (0..9).map(|j| a[k][j] * x[j]).sum::<f64>()) / 100.
        })));
    }
    // The Fortran/SciPy convention allows 1000 reported major iterations.
    let mut solver = kraft::Slsqp::new_with_observer(
        y0.to_vec(),
        &[(0., 1.); 9],
        Box::new(func),
        constraints,
        999,
        1e-12,
        (),
    );
    solver.objective_gradient = Some(Box::new(move |y, g| {
        let x = model::physical(y);
        let c = model::cost_gradient(&x);
        let e = model::emission_gradient(&x);
        for i in 0..9 {
            g[i] = (c[i] + rho * e[i]) * SCALE[i] / 10000.;
        }
        g[0] = (c[0] + rho * e[0] + correction(x[0], rho, ends).1) * SCALE[0] / 10000.;
    }));
    solver.constraint_jacobian = Some(Box::new(move |y, jac| {
        let equalities = model::balance_jacobian(&model::physical(y));
        for i in 0..2 {
            for j in 0..9 {
                jac[(i, j)] = equalities[i][j] * SCALE[j] / [600., 150.][i];
            }
        }
        for i in 0..8 {
            for j in 0..9 {
                jac[(i + 2, j)] = -a[i][j] * SCALE[j] / 100.;
            }
        }
        for i in 0..10 {
            jac[(i, 9)] = 0.;
        }
    }));
    let (status, message) = loop {
        match solver.step() {
            Ok(kraft::SlsqpMode::Success) => {
                break (0, "Optimization terminated successfully".to_string())
            }
            Ok(_) => {}
            Err(error) => break (error as i32, error.message().to_string()),
        }
    };
    let x = model::physical(&solver.x);
    let balance = model::balances(&x);
    let margin = model::minimum_margin(&x);
    let cost = model::cost(&x);
    let emission = model::emission(&x);
    let j = cost + rho * emission;
    let finite = x.iter().chain(balance.iter()).all(|v| v.is_finite())
        && cost.is_finite()
        && emission.is_finite();
    Run {
        region,
        start: 0,
        initial_x: model::physical(&y0),
        x,
        cost,
        emission,
        j_original: j,
        j_optimized: j + correction(x[0], rho, ends).0,
        balance,
        min_margin: margin,
        feasible: finite && balance.iter().all(|v| v.abs() <= 1e-6) && margin >= -1e-6,
        solver_success: status == 0,
        status,
        message,
        iterations: solver.iter_count(),
        nfev: solver.function_evaluations,
    }
}

fn solve_one(
    reference: &Reference,
    inputs: &SobolInputs,
    phase: &str,
    t: f64,
    variant: &str,
    seed: u32,
    extras: &[Point],
) -> Result<Record> {
    let input = inputs
        .records
        .iter()
        .find(|s| s.phase == phase && s.seed == seed)
        .context("missing Sobol seed")?;
    ensure!(
        input.sobol_numerators.len() == input.random_starts,
        "Sobol input count mismatch"
    );
    let mut starts: Vec<Point> = input
        .sobol_numerators
        .iter()
        .map(|q| std::array::from_fn(|i| q[i] as f64 / inputs.denominator))
        .collect();
    starts.push(model::scaled(&repaired_witness()?));
    starts.extend(extras.iter().map(model::scaled));
    let rho = reference.rho_star - t;
    let ends = if variant == "surrogate" {
        reference.patch(t)?
    } else {
        None
    };
    let clock = Instant::now();
    let mut runs = Vec::new();
    for region in 0..3 {
        for (start, y) in starts.iter().enumerate() {
            let mut row = optimize(*y, region, rho, ends);
            row.start = start;
            runs.push(row);
        }
    }
    let feasible_runs = runs.iter().filter(|r| r.feasible).count();
    let best = runs
        .iter()
        .filter(|r| r.feasible)
        .min_by(|a, b| a.j_optimized.total_cmp(&b.j_optimized))
        .cloned();
    let record = Record {
        t,
        rho,
        variant: variant.into(),
        phase: phase.into(),
        seed,
        nstarts_per_region: starts.len(),
        best,
        seconds: clock.elapsed().as_secs_f64(),
        feasible_runs,
        runs,
    };
    write_output(
        &format!("dispatch/{phase}"),
        &record.filename(),
        &serde_json::to_value(&record)?,
    )?;
    Ok(record)
}

fn cross_starts(records: &[Record], t: f64) -> Result<Vec<Point>> {
    // Source Path.glob order on the recorded platform: original 101,202,303,
    // surrogate 101,202,303. Preserve duplicates, including identity controls.
    let mut result = Vec::new();
    for variant in ["original", "surrogate"] {
        for seed in PRIMARY_SEEDS {
            let rec = records
                .iter()
                .find(|r| {
                    r.phase == "primary" && r.t == t && r.variant == variant && r.seed == seed
                })
                .context("missing primary cross start")?;
            result.push(rec.best()?.x);
        }
    }
    Ok(result)
}

fn max_difference(a: &Point, b: &Point) -> f64 {
    (0..9).map(|i| (a[i] - b[i]).abs()).fold(0., f64::max)
}
fn range(values: impl Iterator<Item = f64>) -> f64 {
    let (lo, hi) = values.fold((f64::INFINITY, f64::NEG_INFINITY), |(lo, hi), v| {
        (lo.min(v), hi.max(v))
    });
    hi - lo
}
fn maximum(values: impl Iterator<Item = f64>) -> f64 {
    values.fold(0., f64::max)
}

fn analyze(reference: &Reference, records: &[Record]) -> Result<Value> {
    let mut independently_validated = 0;
    let mut max_residual = 0_f64;
    for rec in records {
        for row in &rec.runs {
            if row.feasible {
                let (c, e, balance, polygons) = model::independent(&row.x);
                ensure!(
                    (c - row.cost).abs() < 1e-8 && (e - row.emission).abs() < 1e-10,
                    "independent objective mismatch"
                );
                ensure!(
                    balance.iter().all(|v| v.abs() <= 1e-6) && polygons,
                    "independent feasibility mismatch"
                );
                independently_validated += 1;
                for b in balance {
                    max_residual = max_residual.max(b.abs());
                }
            }
        }
    }
    let mut control_j = 0_f64;
    let mut control_x = 0_f64;
    for sur in records
        .iter()
        .filter(|r| r.t <= 0. && r.variant == "surrogate")
    {
        let orig = records
            .iter()
            .find(|r| {
                r.t == sur.t
                    && r.phase == sur.phase
                    && r.seed == sur.seed
                    && r.variant == "original"
            })
            .context("missing identity pair")?;
        control_j = control_j.max((sur.best()?.j_original - orig.best()?.j_original).abs());
        control_x = control_x.max(max_difference(&sur.best()?.x, &orig.best()?.x));
    }
    let mut summary = Vec::new();
    for t in CASES {
        let selected: Vec<&Record> = records.iter().filter(|r| r.t == t).collect();
        let orig: Vec<&Record> = selected
            .iter()
            .copied()
            .filter(|r| r.variant == "original")
            .collect();
        let sur: Vec<&Record> = selected
            .iter()
            .copied()
            .filter(|r| r.variant == "surrogate")
            .collect();
        let ob: Vec<&Run> = orig.iter().map(|r| r.best()).collect::<Result<_>>()?;
        let sb: Vec<&Run> = sur.iter().map(|r| r.best()).collect::<Result<_>>()?;
        let bo = *ob
            .iter()
            .min_by(|a, b| a.j_original.total_cmp(&b.j_original))
            .context("no original best")?;
        let bs = *sb
            .iter()
            .min_by(|a, b| a.j_optimized.total_cmp(&b.j_optimized))
            .context("no surrogate best")?;
        let best_reference = selected
            .iter()
            .flat_map(|r| r.runs.iter())
            .filter(|r| r.feasible)
            .map(|r| r.j_original)
            .min_by(f64::total_cmp)
            .context("no reference incumbent")?;
        let mut paired = Vec::new();
        for r in &sur {
            let o = orig
                .iter()
                .find(|o| o.phase == r.phase && o.seed == r.seed)
                .context("missing original pair")?;
            let rb = r.best()?;
            let ob = o.best()?;
            paired.push(json!({"phase":r.phase,"seed":r.seed,"dC":rb.cost-ob.cost,"dR":rb.emission-ob.emission,
                "dJ":rb.j_original-ob.j_original,"max_schedule_change":max_difference(&rb.x,&ob.x),"surrogate_excess":rb.j_original-best_reference}));
        }
        let polished: Vec<&Record> = orig
            .iter()
            .copied()
            .filter(|r| r.phase == "pooled-validation")
            .collect();
        let polished_bests: Vec<&Run> = polished.iter().map(|r| r.best()).collect::<Result<_>>()?;
        let mut changes = Vec::new();
        for primary in orig.iter().filter(|r| r.phase == "primary") {
            let base = primary.best()?;
            let best_polish = polished
                .iter()
                .flat_map(|r| r.runs.iter())
                .filter(|r| r.feasible && max_difference(&r.initial_x, &base.x) < 1e-8)
                .min_by(|a, b| a.j_original.total_cmp(&b.j_original))
                .context("missing primary incumbent polish")?;
            changes.push(json!({"primary_seed":primary.seed,"improvement":(base.j_original-best_polish.j_original).max(0.),
                "schedule_change":max_difference(&base.x,&best_polish.x)}));
        }
        let original_range = range(ob.iter().map(|r| r.j_original));
        let polished_range = range(polished_bests.iter().map(|r| r.j_original));
        let improvement = maximum(changes.iter().map(|r| r["improvement"].as_f64().unwrap()));
        let schedule_polish = maximum(
            changes
                .iter()
                .map(|r| r["schedule_change"].as_f64().unwrap()),
        );
        let coordinate_range =
            maximum((0..9).map(|i| range(polished_bests.iter().map(|r| r.x[i]))));
        let full_floor = original_range
            .max(polished_range)
            .max(improvement)
            .max(control_j);
        let schedule_floor = coordinate_range.max(schedule_polish).max(control_x);
        let tau = (10. * full_floor).max(0.01);
        let schedule_tau = (10. * schedule_floor).max(0.01);
        let prediction = reference.prediction(t)?;
        let rho = reference.rho_star - t;
        let ends = reference.patch(t)?;
        let primary_pairs: Vec<&Value> =
            paired.iter().filter(|v| v["phase"] == "primary").collect();
        let all_exceed = primary_pairs.len() == 3
            && primary_pairs.iter().all(|v| {
                v["surrogate_excess"].as_f64().unwrap() > tau
                    && v["max_schedule_change"].as_f64().unwrap() > schedule_tau
            });
        let incumbent_p1: Vec<f64> = selected
            .iter()
            .map(|r| r.best().map(|b| b.x[0]))
            .collect::<Result<_>>()?;
        summary.push(json!({
            "t":t,"rho":rho,"use_surrogate":prediction["use_surrogate"],"predicted_rmse":prediction["law_rmse"],
            "reference_rmse":(reference.loss(t)?/65.).sqrt(),"projection_interval":ends,
            "original_C":bo.cost,"original_R":bo.emission,"original_J":bo.j_original,
            "surrogate_C":bs.cost,"surrogate_R":bs.emission,"surrogate_original_J":bs.j_original,
            "original_x":bo.x,"surrogate_x":bs.x,"best_known_original_reference":best_reference,
            "max_paired_abs_J_difference":maximum(paired.iter().map(|r|r["dJ"].as_f64().unwrap().abs())),
            "max_paired_abs_C_difference":maximum(paired.iter().map(|r|r["dC"].as_f64().unwrap().abs())),
            "max_paired_abs_R_difference":maximum(paired.iter().map(|r|r["dR"].as_f64().unwrap().abs())),
            "max_paired_schedule_change":maximum(paired.iter().map(|r|r["max_schedule_change"].as_f64().unwrap())),
            "original_reproducibility_floor":full_floor,
            "noise_floor_components":{"original_record_best_range":original_range,"polished_original_best_range":polished_range,"further_polish_improvement":improvement,"identity_control_difference":control_j},
            "schedule_noise_floor":schedule_floor,
            "schedule_noise_components":{"polished_original_coordinate_range":coordinate_range,"further_polish_coordinate_change":schedule_polish,"identity_control_difference":control_x},
            "further_polish_diagnostics":changes,"demonstration_tau":tau,"schedule_tau":schedule_tau,
            "max_surrogate_excess":maximum(paired.iter().map(|r|r["surrogate_excess"].as_f64().unwrap())),
            "all_incumbent_P1":incumbent_p1,"unit1_correction_at_contact":correction(reference.p_star,rho,ends).0,
            "correction_at_surrogate_solution":correction(bs.x[0],rho,ends).0,"paired":paired,
            "primary_all_three_objective_and_schedule_exceed":all_exceed
        }));
    }
    let minimum_best_p1 = records
        .iter()
        .filter_map(|r| r.best.as_ref())
        .map(|r| r.x[0])
        .fold(f64::INFINITY, f64::min);
    let maximum_best_p1 = records
        .iter()
        .filter_map(|r| r.best.as_ref())
        .map(|r| r.x[0])
        .fold(f64::NEG_INFINITY, f64::max);
    let maximum_paired_j = maximum(
        summary
            .iter()
            .map(|r| r["max_paired_abs_J_difference"].as_f64().unwrap()),
    );
    let maximum_paired_x = maximum(
        summary
            .iter()
            .map(|r| r["max_paired_schedule_change"].as_f64().unwrap()),
    );
    Ok(
        json!({"status":"recomputed in Rust; local multi-start results",
        "method":"Kraft SLSQP; analytic derivatives; exact CHP6 region union",
        "full_system_runs":records.len(),"local_optimizer_calls":records.iter().map(|r|r.runs.len()).sum::<usize>(),
        "independently_validated_feasible_runs":independently_validated,"max_independent_balance_residual":max_residual,
        "all_returned_runs_feasible":records.iter().flat_map(|r|r.runs.iter()).all(|r|r.feasible),
        "settings":{"ftol":1e-12,"maxiter":1000,"balance_tolerance":1e-6,"margin_tolerance":1e-6},
        "identity_control_max_J_difference":control_j,"identity_control_max_schedule_difference":control_x,
        "minimum_best_P1":minimum_best_p1,"maximum_best_P1":maximum_best_p1,
        "maximum_paired_original_objective_change":maximum_paired_j,
        "maximum_paired_coordinate_change":maximum_paired_x,"summary":summary}),
    )
}

pub fn run() -> Result<()> {
    let reference = Reference::load()?;
    let inputs: SobolInputs = serde_json::from_str(include_str!("dispatch/sobol_starts.json"))?;
    ensure!(
        inputs.denominator == 1073741824.,
        "Sobol denominator mismatch"
    );
    let predictions: Vec<Value> = CASES
        .iter()
        .map(|t| reference.prediction(*t))
        .collect::<Result<_>>()?;
    write_output(
        "dispatch",
        "frozen-predictions",
        &json!({"source":"Li et al. 2018 Appendix A.2 test system 2",
        "analyst_rmse_budget":0.01,"integrated_loss_budget":0.0065,"seeds":PRIMARY_SEEDS,"cases":predictions,
        "reference_source":"references/reference-results.json","policy_frozen_before_dispatch":true}),
    )?;
    let mut records = Vec::with_capacity(108);
    for t in PRIMARY_CASES {
        for seed in PRIMARY_SEEDS {
            for variant in ["original", "surrogate"] {
                let record = solve_one(&reference, &inputs, "primary", t, variant, seed, &[])?;
                eprintln!(
                    "dispatch primary t={t} {variant} seed={seed}: {}/{} feasible",
                    record.feasible_runs,
                    record.runs.len()
                );
                records.push(record);
            }
        }
    }
    for t in [8., 4.] {
        let extra = cross_starts(&records, t)?;
        for seed in [404, 505, 606] {
            for variant in ["original", "surrogate"] {
                records.push(solve_one(
                    &reference,
                    &inputs,
                    "confirmation",
                    t,
                    variant,
                    seed,
                    &extra,
                )?);
            }
        }
    }
    for t in CASES {
        let extra = cross_starts(&records, t)?;
        for seed in [707, 808, 909] {
            for variant in ["original", "surrogate"] {
                records.push(solve_one(
                    &reference,
                    &inputs,
                    "pooled-validation",
                    t,
                    variant,
                    seed,
                    &extra,
                )?);
            }
        }
    }
    ensure!(
        records.len() == 108 && records.iter().map(|r| r.runs.len()).sum::<usize>() == 3852,
        "dispatch protocol count mismatch"
    );
    let phase_order = |s: &str| match s {
        "primary" => 0,
        "confirmation" => 1,
        _ => 2,
    };
    records.sort_by_key(|r| (phase_order(&r.phase), r.filename()));
    let report = analyze(&reference, &records)?;
    write_output("dispatch", "dispatch-summary", &report)?;
    write_output("dispatch", "summary-rows", &report["summary"])?;
    let record_index: Vec<Value>=records.iter().map(|r|json!({"phase":r.phase,"t":r.t,"variant":r.variant,"seed":r.seed,
        "nstarts_per_region":r.nstarts_per_region,"local_optimizer_calls":r.runs.len(),"feasible_runs":r.feasible_runs,
        "file":format!("{}/{}.json",r.phase,r.filename())})).collect();
    write_output("dispatch", "record-index", &json!(record_index))?;
    write_output(
        "dispatch",
        "model-inputs",
        &json!({"variable_names":model::NAMES,"lower_bounds":LO,"upper_bounds":model::HI,
        "solver_scale":SCALE,"CHP5_vertices_HP":model::V5,"CHP6_vertices_HP":model::V6,"published_witness":model::WITNESS,
        "repaired_witness":repaired_witness()?,"loss_convention":"published_eq6_single_cross_block","machine":crate::io::machine()}),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An equality and an active inequality jointly determine the exact optimum.
    /// This exercises the new derivative callbacks and both constraint types.
    #[test]
    fn analytic_kraft_equality_and_active_inequality() {
        let constraints = vec![
            kraft::Constraint::Eq(Box::new(|x: &[f64]| x[0] + x[1] - 1.)),
            kraft::Constraint::Ineq(Box::new(|x: &[f64]| x[1] - 0.2)),
        ];
        let mut solver = kraft::Slsqp::new_with_observer(
            vec![0.5, 0.5],
            &[(0., 1.); 2],
            Box::new(|x: &[f64]| (x[0] - 2.).powi(2) + (x[1] - 1.).powi(2)),
            constraints,
            99,
            1e-12,
            (),
        );
        solver.objective_gradient = Some(Box::new(|x, g| {
            g[0] = 2. * (x[0] - 2.);
            g[1] = 2. * (x[1] - 1.);
        }));
        solver.constraint_jacobian = Some(Box::new(|_, j| {
            j[(0, 0)] = 1.;
            j[(0, 1)] = 1.;
            j[(1, 0)] = 0.;
            j[(1, 1)] = 1.;
            j[(0, 2)] = 0.;
            j[(1, 2)] = 0.;
        }));
        loop {
            if solver.step().expect("constrained quadratic solves") == kraft::SlsqpMode::Success {
                break;
            }
        }
        assert!((solver.x[0] - 0.8).abs() < 1e-8 && (solver.x[1] - 0.2).abs() < 1e-8);
        assert!((solver.x.iter().sum::<f64>() - 1.).abs() < 1e-10);
        assert!(solver.function_evaluations > 0 && solver.function_evaluations < 50);
    }

    #[test]
    fn dispatch_gradients_match_directional_differences() {
        // Stay away from valve cusps and polygon vertices.
        let x = [51., 83., 107., 170., 140., 88., 61., 48., 41.];
        let c = model::cost_gradient(&x);
        let e = model::emission_gradient(&x);
        let jac = model::balance_jacobian(&x);
        for i in 0..9 {
            let mut l = x;
            let mut r = x;
            let h = 1e-4;
            l[i] -= h;
            r[i] += h;
            assert!(((model::cost(&r) - model::cost(&l)) / (2. * h) - c[i]).abs() < 1e-7);
            assert!(((model::emission(&r) - model::emission(&l)) / (2. * h) - e[i]).abs() < 1e-8);
            let bl = model::balances(&l);
            let br = model::balances(&r);
            for k in 0..2 {
                assert!(((br[k] - bl[k]) / (2. * h) - jac[k][i]).abs() < 1e-8);
            }
        }
        let (ic, ie, ib, _) = model::independent(&x);
        assert!((ic - model::cost(&x)).abs() < 1e-8 && (ie - model::emission(&x)).abs() < 1e-10);
        for k in 0..2 {
            assert!((ib[k] - model::balances(&x)[k]).abs() < 1e-10);
        }
    }

    #[test]
    fn recorded_sobol_protocol_has_all_nine_seeds() {
        let inputs: SobolInputs =
            serde_json::from_str(include_str!("dispatch/sobol_starts.json")).unwrap();
        assert_eq!(inputs.records.len(), 9);
        assert_eq!(
            inputs
                .records
                .iter()
                .map(|s| s.random_starts)
                .sum::<usize>(),
            87
        );
        for r in inputs.records {
            assert_eq!(r.random_starts, r.sobol_numerators.len());
            for q in r.sobol_numerators {
                assert!(q.iter().all(|v| *v < 1073741824));
            }
        }
    }
}
