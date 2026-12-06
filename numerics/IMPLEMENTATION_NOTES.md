# Implementation notes

The Rust workspace implements the numerical procedures of Section 4 of
*Predicting Convex-Fitting Loss Near Critical Multiobjective Preferences*.
The original data are archived in [`../data/`](../data/README.md).
The completed Linux run is documented in [COMPARISON.md](COMPARISON.md) and
[output/VERIFY_REPORT.md](output/VERIFY_REPORT.md).

## Dependencies and execution

`rust-toolchain.toml` selects Rust 1.94.1, all crates use edition 2021, and
`Cargo.lock` fixes the dependency versions. The shared library uses safe Rust.
Cargo supplies the numerical dependencies.

| Component | Choice and purpose |
|---|---|
| Clarabel 0.11.1 | Sparse convex quadratic programs (QPs) using the same solver-core version as the original Python runs |
| astro-float 0.9.6 | Arbitrary-precision arithmetic, elementary functions and directly parsed decimal constants |
| serde and serde_json | Typed records and numerical JavaScript Object Notation (JSON) output |
| csv | Comma-separated value (CSV) tables and output validation |
| anyhow | Error propagation with computation and file context |
| Vendored Kraft sequential least-squares programming (SLSQP) | Safe Rust implementation supporting the dispatch equality and inequality constraints |

The interval QPs use gap and feasibility tolerances `1e-11` with at most
250 iterations. `PCFL_INTERVAL_TOLERANCE` permits a sensitivity study and
records the selected tolerance in the output. Angular QPs retain `1e-12`
tolerances, 10,000 iterations, a 60-second limit, and the original
regularization and refinement settings.

`PCFL_OUTPUT_DIR` selects a fresh output directory for a new run. `run_all`
attempts every item and writes the verification report, returning failure if
an item or a required check fails. All 25 tests passed in the documented
Linux build; the tests cover quadrature, affine fits, printed rounding,
dispatch derivatives and constrained optimization, deterministic inputs,
and the vendored solver's linear algebra.

## Implementation choices

1. **Binary64 patch roots.** SciPy's MINPACK `hybr` call is replaced by a
   centered-difference, backtracked two-variable Newton iteration. The stable
   chord moments, curvature-root initialization, 32/64-point quadrature and
   `1e-9` step tolerance are retained. A residual condition also guards
   convergence.
2. **High-precision arithmetic.** astro-float replaces Decimal and mpmath.
   Contact constants use 80 decimal digits, interval references 60, derivative
   checks 70, and angular references 60 and 90, with 64 guard bits. Guard
   digits express working precision; per-digit error bounds are uncomputed. Library trigonometric functions replace the
   contact calculation's explicit Taylor sums.
3. **Quadrature and roots.** Interval references use 64-node Gauss–Legendre
   integration checked at 96 nodes, replacing adaptive `mpmath.quad`. The
   moment tolerance changes from `1e-48` to `1e-68`. Angular references use
   safeguarded secant/bisection and 128-node quadrature checked at 96 nodes;
   finite trigonometric moments use closed forms. The independent binary64
   angular calculation uses bisection in place of SciPy Brent.
4. **Dispatch solver.** A vendored implementation of Kraft's SLSQP retains
   both equality constraints, the exact three-region feasible set, analytic
   derivatives, scaling, multistart seeds and cross-polishing protocol.
   Arithmetic and reduction order can change the final iterate. All 3852
   local calls in the documented run returned status 0 and feasible points;
   3832 had the same iteration count as the original SciPy runs.
5. **Deterministic random inputs.** The 87 normalized nine-dimensional Sobol
   inputs are stored as integer numerators divided by `2^30`, preserving the
   original scrambled sequence across languages.
   Incumbents, repaired balance witnesses and cross-polish starts are
   recomputed by the current run.
6. **Storage.** Rust emits JSON and CSV in place of compressed NumPy array archives (NPZ). Record arrays
   use ordinary column tables; nested objects use `json_pointer,value` rows.
   High-precision values are decimal strings. The original NPZ files remain
   in the data archive.
7. **Table 3 coverage.** The original arithmetic record contains polynomial,
   hyperbolic-cosine and nested angular checks. Rust additionally differentiates the
   exponential interval target and writes all three final Table 3 interval
   targets, in paper order, with complete leading coefficients. This extra
   check is identified separately from the original run records.

Rust does not reproduce the paper's measured times—Table 2, 0.652 milliseconds (ms) against 33.017 ms, the 0.520 ms contact calculation and the 32.365 ms difference—from the original Python implementation (CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1, one thread, AMD Ryzen 7 8845HS, Windows 11), recorded in [`data/`](../data/README.md).

## Vendored SLSQP provenance and license

The solver is derived from `slsqp-rssl` 0.1.0, upstream commit
`4091ed1215556e6d7ccc334c17a3f6333f52c547`. Its original Massachusetts Institute of Technology (MIT) license and
copyright notice are retained in
[dispatch/kraft/LICENSE](crates/predict-convex-fit-loss/src/dispatch/kraft/LICENSE).
The notice covers the vendored component.

The vendored interface supports equality and inequality constraints. Local changes add analytic
gradient and Jacobian callbacks, avoid overlapping mutable Householder
storage, restore Kraft convergence and Broyden–Fletcher–Goldfarb–Shanno (BFGS) reset conditions, clamp steps and
iterates to bounds, and preserve Givens/nonnegative least-squares (NNLS) sign and tie behavior. Upstream
test modules are retained. The exact upstream reference and changed routines
are recorded in
[UPSTREAM.md](crates/predict-convex-fit-loss/src/dispatch/kraft/UPSTREAM.md).

## Numerical source correspondence

| Original run group | Final paper item | Rust modules |
|---|---|---|
| Contact constants and pre-fit predictions | §4.1; §4.2 budget inverse | `contact.rs`, `hp.rs` |
| Affine references and interval refinement | §4.2 Table 1 | `references.rs`, `qp.rs`, `qp_refinement.rs` |
| Timing and screening | §4.3 Table 2 and text | `timing.rs`, `screening.rs`, `model.rs`, `roots.rs`, `quadrature.rs` |
| Seven-unit dispatch | §4.3 | `dispatch.rs`, `dispatch/model.rs`, `dispatch/kraft/` |
| Objective and curvature curves | Figure 1 | `figure1.rs` |
| Derivative and loss-power checks | §4.4 Table 3 | `table3.rs` |
| Angular references and QPs | §4.5 Table 4 | `angular.rs`, `angular_qp.rs` |

The engineering model uses Appendix A.2 of Li et al., *Energy* 162 (2018),
237–254, digital object identifier (DOI) `10.1016/j.energy.2018.07.200`. Dispatch uses the single
cross-block loss term printed in the source model's Eq. (6). Emissions are
computed from its appendix equations.

`data/SOURCE_MANIFEST.json` retains Secure Hash Algorithm 256-bit (SHA-256) digests of the 25 original source
scripts and their historical relative names. Those historical names identify the source scripts.
Algorithm details are in [notes/interval.md](notes/interval.md),
[notes/angular.md](notes/angular.md) and [notes/dispatch.md](notes/dispatch.md).

## Verification mapping

`data/NUMBER_CHECKS.original.json` preserves the original 134-entry list.
`data/NUMBER_CHECKS.json` supplies the Rust output fields and corrects
ambiguous text matches. Identifier (ID) 96 uses the camera-ready `3.85e-8`; IDs 111, 124,
127 and 128 use their intended quantities. ID 132 checks the computed
39-sample count, and ID 133 checks the representation identity. The public
[number map](../data/NUMBER_MAP.md) records actual final paper locations,
including the Table 2 rows retained only as supplementary timing records.

Each run computes losses, endpoints and optimized dispatches from the model;
expected values serve tests and verification.
Deterministic checks use the printed decimal rounding cell. Solver outcomes
and timings are reported separately, with every status retained. The numerical witnesses use floating-point arithmetic without outward-rounded error bounds.

## Execution and output details

The package is `predict-convex-fit-loss`, with library `predict_convex_fit_loss`.
The release build produces the library and eleven binaries without warnings in the documented run.
After building, run `./target/release/run_all` on Linux or macOS, or `.\target\release\run_all.exe` on Windows, keeping the working directory at `numerics/`.

The full item order is `contact`, `references`, `qp_refinement`, `timing`,
`screening`, `dispatch`, `table3`, `angular`, `figure1`, then `verify`.
`qp_refinement` and `timing` read newly generated references.
`screening` reads the first repetition's timed queries and refits the selected queries.
`dispatch` reads reference patch endpoints and generates references if absent.
The contact, references, Table 3, angular and Figure 1 programs can run independently.

Record arrays produce column tables; nested objects use a lossless
`json_pointer,value` layout, and nested record cells contain JSON.
High-precision values are decimal strings to preserve their precision on import.
The interval tolerance override applies to `qp_refinement`, `timing` and `run_all`;
it leaves angular settings unchanged and is recorded in the output.

```sh
PCFL_INTERVAL_TOLERANCE=1e-12 cargo run --release --locked --bin qp_refinement
```

The saved verification report describes the 2026-12-01 run.
Other outputs are generated locally and ignored by Git.
The machine used rustc 1.94.1 (e408947bf 2026-03-25), Cargo 1.94.1,
Clarabel 0.11.1 and astro-float 0.9.6; timed methods used one thread.
Every timing run writes processor, logical processor count, operating system,
kernel, compiler and Cargo versions, solver version, load average and timestamp
to `output/timing/machine.json`.

## Preserved numerical protocols

The unit model uses the published Appendix A.2 decimal coefficients and the
original power coordinate on `[10,75]` megawatts (MW). Continuous references solve the two
zero-moment equations from curvature-root initializations.
Interval QPs retain the exact mass matrix, second-difference constraints,
`t²` variable scaling, 16-point assembly, 32-point final loss and an independent
64-point validation integral. Raw losses, corrected losses, lift history,
stored-node curvature, solver residuals and statuses are retained.

Timing is serial, with warmup, three complete repetitions, and rotated method
order. Preparation, query and total medians are calculated separately.
Serialization and process startup are outside the measured intervals; query
loop bookkeeping is included. The 27 trial records and 1134 query records are
retained. Timing compares outputs of different accuracy and includes the
specialized moment-fit baseline.

Dispatch retains both equality constraints, coupled feasible regions, the
published single cross-block loss convention, analytic derivatives, all
original seeds and the full multistart protocol. Every incumbent and cross-polish start
comes from the current computation. We report local-solver maxima and statuses.

Angular QPs use periodic piecewise-sine interpolation, nonnegative nodes and
derivative jumps, 16-point assembly and 64-point final loss. All source cases
are retained, including the historical small-parameter failures, the
2048/4096-node comparisons, and the six added-family 8192-node follow-ups.
The unit-disk loss equals one quarter of the angular squared loss. Finite `Solved` and `AlmostSolved` returns enter fitted comparisons;
failed iterates remain diagnostics.


Verification marks deterministic values PASS or FAIL, solver outcomes REPORTED,
and current timings MEASURED. It checks all 134 inventory entries and additional
protocol requirements, including 298 JSON outputs and their CSV companions.
Missing artifacts, invalid records, failed deterministic comparisons or failed
required feasibility checks cause failure. Every QP status remains unchanged
after the feasibility correction.

## Original archive and environments

The original archive contains 313 files: 216 JSON, 8 CSV and 89 NPZ files.
Its compressed size is 7,925,154 bytes (7.93 megabytes; 7.56 mebibytes), and its contents
occupy 13,523,110 bytes after extraction.
Run-group paths use the final paper numbering and preserve the layout within each group.
The archive holds the original result data and timing records.
The table lists the recorded environments.

| Item | Original software and arithmetic | Original hardware and operating system | Record or provenance |
|---|---|---|---|
| Contact constants and exact arithmetic checks | Python standard-library Decimal, 80 digits; 160 trigonometric series terms and 16 Newton iterations for the final contact calculation | Processor, operating system and Python patch version not recorded in these JSON files | `4.1_contact/FINAL_MATH_CHECKS.json`, `MATH_CHECKS.json` |
| Pre-fit predictions and continuous interval references | Python with mpmath, 60 decimal digits; package and interpreter versions not retained with these results | Processor and operating system not recorded | `4.1_predictions/predictions-before-fitting.json`, `4.2_table1/reference_60digit/reference-results.json`; original source provenance in `data/SOURCE_MANIFEST.json` |
| Binary64 interval patch, QP refinement, timing and screening | CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1; Institute of Electrical and Electronics Engineers (IEEE) binary64; one thread | AMD Ryzen 7 8845HS, 8 physical cores and 16 logical processors; Windows 11 build 26200 | `4.3_timing_screening/machine.json`, `cpu.json`; final interval experiment used the same implementation and environment |
| Full-system dispatch | Python and SciPy SLSQP with analytic derivatives; binary64; `ftol=1e-12`, maximum 1000 iterations | Optimizer records do not retain processor, operating system or package versions | `4.3_dispatch/dispatch-summary.json` and batch records; the separate model audit records Python 3.13 and NumPy without an exact NumPy version |
| Figure 1 | Python standard library, binary64 evaluation of the model and extraction of existing results | Processor, operating system and Python version not recorded | `figure1/provenance.json` and its original extraction-script provenance |
| Table 3 and composite-target checks | Python with mpmath, 70 decimal digits; exact package versions not recorded | Processor and operating system not recorded | `4.4_table3/checks.json` |
| Exponential-cosine high-precision reference | Python 3.12.3, mpmath 1.3.0; 60/90-digit comparison | Processor and operating system not recorded in this result | `4.5_table4/exponential_cosine/law_results.json`, `/environment` and `/precision_validation` |
| Exponential-cosine independent reference | Python 3.12.11, NumPy 2.3.2, SciPy 1.16.1; binary64 Brent roots and 96/192-point Gauss checks | Processor and operating system not recorded in this result | `4.5_table4/exponential_cosine/independent_reference.json`, `/metadata` |
| Three added angular-family references | Python 3.12.3, mpmath 1.3.0, NumPy 1.26.4, SciPy 1.11.4; 60/90 digits and independent 64/128-point Gauss checks | x86_64 Linux 6.17.0-35-generic, glibc 2.39; processor model not recorded | `4.5_table4/three_added_families/reference/reference_results.json`, `/metadata` |
| All angular QPs | CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1; binary64 | Windows 11 build 26200; QP metadata do not independently record the processor model or thread settings | `4.5_table4/*/qp_baseline/all_results.json`, `/metadata` |


Table 2 prints the 96-query rows; the text gives totals for 6 and 24 queries.
The archive retains all three sizes, including their preparation and query
breakdowns. The reported saving is the difference between the 96-query median totals.

The public number map uses the corrected 134-entry inventory and final paper
locations. It identifies supplementary timing entries outside Table 2 and adds
numerical statements absent from that inventory. Protocol facts such as the
39 dual-potential samples are identified separately when the run data do not
store the count explicitly.

The Table 3 arithmetic record checks polynomial, hyperbolic-cosine and nested
angular targets. For the exponential interval target, the paper supplies the symbolic row, and
archived exact arithmetic supports its universal coefficient and exponent;
the derivative check was added in Rust. The original Table 4 budget
rows are 1e-6, 1e-8 and 1e-10.
