# Full-system dispatch

Section 4.3 is implemented in `crates/predict-convex-fit-loss/src/dispatch.rs` and its
`dispatch/` modules. Run `cargo run --release --bin dispatch`. The program
reads the freshly generated `references/reference-results.json`; if that
file does not exist, it runs the Rust reference calculation first. It then
recomputes every local optimization, overwriting its own output records.
The model, deterministic inputs and original protocol define each run.

| Phase | Cases | Seeds | Starts per region | Records | Local calls |
|---|---|---|---:|---:|---:|
| primary | 0, 0.25, 0.5, 1, 2, 4, 8, -1 | 101, 202, 303 | 12 Sobol + 1 repaired witness | 48 | 1,872 |
| confirmation | 8, 4 | 404, 505, 606 | 16 Sobol + 1 witness + 6 primary incumbents | 12 | 828 |
| pooled-validation | -1, 0, 0.25, 0.5, 1, 2, 4, 8 | 707, 808, 909 | 1 Sobol + 1 witness + 6 primary incumbents | 48 | 1,152 |
| total | | | | 108 | 3,852 |

Every record runs both balance equalities and one of three exact linear
combined heat and power (CHP) unit 6 regions. The three regions cover heat intervals [0,15.9], [15.9,75],
and [75,135.6]. Their union preserves the nonconvex CHP6 polygon. CHP5's
two lower faces and its upper face, and both CHP6 upper faces, are present
in every region. Region order is 0, 1, 2. The paired variants are original
then surrogate. All eight cases are evaluated in both variants, including
the cases whose frozen policy declines the surrogate.

Cross-polish starts are the six computed primary incumbents in
the source order: original seeds 101,202,303 followed by surrogate seeds
101,202,303. Duplicate points are retained, including identity controls.
Pooled validation uses primary incumbents. The published
Table 3 input `BCS1` is repaired by Brent solving for P4 on [40,250] with
absolute tolerance 1e-12, keeping its other coordinates fixed.

`dispatch/sobol_starts.json` contains only the 87 nine-dimensional random
inputs needed for the nine seeds. The original generator was
`scipy.stats.qmc.Sobol(d=9, scramble=True, seed=seed)` followed by
`random_base2(ceil(log2(nstarts)))[:nstarts]`. The inputs are recorded as
integer numerators over 2^30, preserving the source's exact binary values.
They were recovered from the recorded initial coordinates, then checked
by regenerating the forward affine transform. All 2,448 appearances of
random starts in all original region/batch records matched exactly.
The fixture's Secure Hash Algorithm 256-bit (SHA-256) digest is
`d6a988835bce5c6f5f84308522b254afeed80c45bc5d284534c10394ade617d3`.

The source model retains all seven costs and emissions, valve ripples and
their selected zero derivative when absolute sine is at most 1e-12,
the nine original bounds, and both demands (600 megawatts (MW) and 150 thermal megawatts (MWth)).
Published Eq. (6) contains the ordinary-power/CHP cross block once. The
optimization uses its symmetric matrix with the off-diagonal cross
blocks halved. The independent evaluator sums the printed blocks
directly. The heat-only solver upper bound 150 is implied by heat balance
and nonnegative other heats; the independent bound check retains the
published 2695.2 bound.

Only the first unit receives a correction. The high-precision reference
endpoints are converted to binary64, as in the source. Inside the open
patch interval, the chord-minus-target value and slope-minus-derivative
replace the unit contribution. Outside that interval the correction is
exactly zero. The t <= 0 controls retain the original objective. The law K t^(9/2)
sets the frozen policy.

The variable transformation, objective divisor 10000, equality divisors
600 and 150, inequality divisor 100, analytic gradient/Jacobian, and
ftol 1e-12 match the source. The major-iteration limit is 1000. A returned
point is feasible when both unscaled balances are within 1e-6 and the
minimum original bound/polygon margin is at least -1e-6. Feasibility is
recorded separately from solver success. The best feasible result uses
the optimized objective. An absent feasible incumbent stops dependent
cross-polishing with an error.

Sequential least-squares programming (SLSQP) uses the Rust Kraft implementation from
[`slsqp-rssl` 0.1.0](https://github.com/shuoli84/slsqp-rssl/tree/4091ed1215556e6d7ccc334c17a3f6333f52c547),
commit `4091ed1215556e6d7ccc334c17a3f6333f52c547`. Its Massachusetts Institute of Technology (MIT) license is kept
in [`dispatch/kraft/LICENSE`](../crates/predict-convex-fit-loss/src/dispatch/kraft/LICENSE). The derivative interface, safe Householder
storage, and source-control-flow repairs are listed in
[`dispatch/kraft/UPSTREAM.md`](../crates/predict-convex-fit-loss/src/dispatch/kraft/UPSTREAM.md). Inspection used SciPy's preserved
[`slsqp_optmz.f`](https://github.com/scipy/scipy/blob/v1.15.0/scipy/optimize/slsqp/slsqp_optmz.f).
Local callbacks retain analytic derivatives and equality rows.

The port keeps the Kraft algorithm and protocol. Elementary functions,
dot-product order, reference precision and line-search roundoff can affect
local trajectories and final digits. The documented run used Rust 1.94.1 on Linux on 2026-12-01. In that run all 3,852 local
calls returned status 0 and a feasible point, as in the SciPy records.
Compared call by call with the SciPy records, 3,832 calls have the same
iteration count, the largest difference of an optimized objective is
`2.6e-6` (on values near 13,500), and the largest coordinate difference
is `4.9e-4`. The dispatch claims hold; see [COMPARISON.md](../COMPARISON.md).

The 19 upstream linear-algebra and constrained-optimization tests are retained.
Three added tests cover analytic equality plus an active inequality
with exact optimum (0.8,0.2), full-model derivative consistency, and the
nine-seed input inventory. Run `cargo test -p predict-convex-fit-loss dispatch::`.
All of these tests pass.
