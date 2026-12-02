# Angular computations

`angular::run()` computes the four angular families, their cosine patches, the
representation example, and all 70 archived piecewise-sine quadratic programs
(QPs). It writes JavaScript Object Notation (JSON) and comma-separated value
(CSV) files through the common output layer. All paths below are relative to the
numerics directory or to the supplied numerical-source package.

The implementation is in `crates/predict-convex-fit-loss/src/angular.rs` and
`crates/predict-convex-fit-loss/src/angular_qp.rs`. The reference path uses the common
`hp` arithmetic layer. QPs use the Clarabel 0.11.1 sparse Rust application programming interface
(API). Each path computes its own fits from the targets.

## Source correspondence

| Supplied source | Rust calculation |
|---|---|
| `09_sec6-3_table4/exponential_cosine/run_law.py` | Exponential-cosine coefficient, eight parameters, exact patches, recovery patches, three budgets, 60/90-digit comparison |
| `09_sec6-3_table4/exponential_cosine/independent_reference.py` | Independent binary64 cap calculation using cancellation-resistant exponential residuals, 96/192-point checks |
| `09_sec6-3_table4/three_added_families/reference/reference.py` | Nested, fourfold and two-harmonic cap equations, budget roots, factors 2/1/0.5/0.25, join/stiffness/dual-potential diagnostics |
| `09_sec6-3_table4/three_added_families/reference/DERIVATION.md` | Contact counts, local coefficients, geometric brackets and checked finite ranges |
| `09_sec6-3_table4/validate_ranges.py` | Explicit parameter-range checks with semantic family mapping |
| `09_sec6-3_table4/exponential_cosine/qp_baseline/qp_support_baseline.py` | All 40 exponential-cosine QPs, original scaling, settings, quadrature, residual and lift diagnostics |
| `09_sec6-3_table4/three_added_families/qp_baseline/multiple_qp_baseline.py` | All 30 added-family QPs, data-derived scaling and stored-node lift |
| Both QP `summarize_*.py` files | Status filtering, finest accepted grids, mesh changes, empirical mesh-order diagnostics and observed exponents |
| `09_sec6-3_table4/paper_comparison_data.json` | Budget-table targets used for output comparisons |
| Manuscript representation example | Exact restricted optimum, independent residual integration, quadratic identity checks, full-support patch comparison |

The original parameter inputs and decimal argument rounding are retained. Binary64 hexadecimal comparisons verified that all 12
added-family parameter literals match the archived values exactly. Each
distinct QP is invoked once. The 8192-node runs use the six original smaller-parameter cases.
QPs are assembled directly from the target functions.

## Normalization and equations

For `F(r,theta)=r f(theta)` and `H(r,theta)=r h(theta)`, the unnormalized unit-disk
loss is one quarter of the integrated angular squared loss. For `N` identical
contacts,

```text
C_disk = N * 20*sqrt(5)/567 * kappa^(9/2) / lambda^(5/2)
E_disk = N/2 * integral_0^beta [A*cos(x)-f_t(x)]^2 dx
A = f_t(beta)/cos(beta)
integral_0^beta [A*cos(x)-f_t(x)]*cos(x) dx = 0
```

The contact counts are 1, 1, 4 and 6 for exponential cosine, nested exponential,
fourfold and two harmonic, respectively. The three additional families are checked on
`0<t<=0.1`, `0<t<=0.02` and `0<t<=0.0048`. Every computed budget and scaling
parameter is tested against its own range. Positive join jumps, stiffness at the
join and geometric endpoint, positive endpoint moments and four positive
interior dual-potential samples are checked at reference points. These are
floating-point witness diagnostics.

The representation example uses angular loss. It computes `a=1+t/19`, `b=1/3+t/57`, the loss `2*pi*t^2/19`, direct
quadrature of the squared residual, and three feasible samples of the quadratic
optimality identity at each of nine parameters. It also computes a full-support
patch on an interior `pi/3` bracket. Its numerical check reports the residual-based result.

## Solver and failure handling

The QP basis on each angular interval has weights `sin(delta-x)/sin(delta)` and
`sin(x)/sin(delta)`. The sparse constraints are `y>=0` and
`y_prev+y_next-2*cos(delta)*y>=0`. The mass matrix includes the periodic corner
entries. Target interpolation errors use exponential differences or frequency
identities to avoid subtracting order-one values. The objective is assembled
with 16-point interval Gauss integration, and the loss is recomputed at orders
16, 32 and 64.

The exponential-cosine variables use `y=f_nodes+t^2*z`. The other three families
use `y=f_nodes+s*z`, where
`s=max(t^2, curvature_deficit^2/max(1, curvature_range))`. The objective is divided
by `s^2`, and curvature rows by `delta^2`. The original tolerances remain:
absolute gap, relative gap and feasibility `1e-12`, static regularization
`1e-12`, iterative-refinement absolute and relative tolerances `1e-13`, maximum
10,000 iterations and 60 seconds per invocation. Other settings use the
Clarabel defaults.

The two historical lift protocols are distinct. The exponential benchmark
repairs the intended correction with a constant and a `32*eps*max(1,maxabs(y))`
margin. The added families repair actual stored coefficients with a
`8*eps*max(1,maxabs(y))/(4*sin(delta/2)^2)` margin and then recheck the stored
coefficients. The port retains both diagnostics and uses the corresponding
historical protocol for the budget table. It also reports a stored-node lift
for exponential-cosine runs as an additional diagnostic. The table therefore
uses corrected loss, while mesh comparisons and observed exponents use raw
accepted loss as in the source postprocessing.

The six historically failed cases are retained with their source statuses:
exponential cosine at `t=0.002`, `N=512,1024`, and `t=0.001`,
`N=256,512,1024,2048`. Each new solve records its own status. Finite `Solved` and `AlmostSolved`
returns enter fitted comparisons; other returns keep a rejected-iterate label.

## Arithmetic and validation

The reference calculations use astro-float with 60 or 90 decimal digits plus
64 guard bits, included in decimal output. High-precision 128-point
Gauss–Legendre quadrature replaces adaptive mpmath quadrature, with a
separate 96-point loss check. The nodes and weights are rebuilt at the requested precision. A
safeguarded secant iteration replaces the original root routines and stops on
both a relative residual and a small step, with tolerance
`10^(-requested_decimal_digits-2)`. The independent binary64 path uses
bracketed bisection. The exponential-cosine budget roots
are now also evaluated at both high precisions.

Quadrature and witness checks measure numerical consistency without
outward-rounded error bounds. They require relative differences below `1e-50`
for the precision and high-precision quadrature comparisons and below `1e-8`
for the independent binary64 comparisons. A failed comparison is written to
the reference output and then stops the program.
Root failure, a missing sign change, an out-of-range parameter or a failed
reference sign check returns an error. 
The documented run used Rust 1.94.1 on Linux on 2026-12-01. All four families passed their reference
consistency checks. Of the 70 QPs, 61 reproduce the Python status and
iteration count exactly, 8 keep the status with an iteration count that
differs by at most ten, and one (`cosine`, `t=0.1`, `N=8192`) changes from
`Solved` to `AlmostSolved` with a raw-loss change of `4.6e-9` relatively. The
six `DualInfeasible` cases recur. See [COMPARISON.md](../COMPARISON.md).

## Output pointers for number checks

`references.json` below means `output/angular/references.json`, and likewise for
the other names. Array indices are zero-based.

| Original number-check indices | Output and JSON pointer |
|---|---|
| 103–106 | `references.json`: `/raw/90/{cosine,nested,fourfold,twoharmonic}/C_disk` |
| 107–118 | `references.json`: `/raw/90/{family}/budgets/{0,1,2}/relative_deviation_percent`, family order as above and budget order `1e-6,1e-8,1e-10` |
| 119–122 | `table4.json`: `/rows/{0,1,2,3}/qp_at_budget_1e8/corrected_loss_over_budget_percent`; already in percent |
| 123–124 | `references.json`: `/raw/90/fourfold/kappa`, `/raw/90/fourfold/lambda` |
| 125–126 | `references.json`: `/raw/90/twoharmonic/kappa`, `/raw/90/twoharmonic/lambda` |
| 127–129 | `references.json`: `/raw/90/{nested,fourfold,twoharmonic}/reference_valid_t_interval/1` |
| 130 | `table4.json`: `/max_added_budget_2048_to_4096_relative_change` |
| 131 | `table4.json`: `/max_added_qp_corrected_relative_error` |
| 133 | `representation.json`: `/exact_span_loss_numerical_check_passed`; residuals at `/max_exact_loss_relative_difference` and `/max_quadratic_identity_absolute_residual` |

The mappings correct ambiguous short-token matches, including the fourfold
value 8 and the finite-range endpoints. Formulas and current solver returns
supply reference and table values. A missing accepted budget fit yields a null
aggregate check. Corrected budget losses require a passing lift-feasibility check.
