# Rust results against the original Python results

All Rust values are from one `run_all` execution on 2026-12-01 (machine and
versions in `README.md`). The committed `output/VERIFY_REPORT.md` records
that run; other `output/` files are generated locally. "Python" is the saved
output of the original programs, archived in [`../data/`](../data/README.md). "Printed" is the value in the camera-ready paper.
Section, table and figure numbers are those of the camera-ready paper.

**PASS** marks agreement at printed precision. **DIFF** marks a difference
in a printed digit or solver status, explained below. **SAME** marks
solver-dependent values that agree with the printed value.

## Summary

| Group | Entries | Result |
|---|---:|---|
| Deterministic entries of the 134-entry list | 67 | 67 PASS, 0 FAIL |
| Additional protocol and inventory checks of `verify` | 8 | 8 PASS |
| Solver-dependent entries of the list | 32 | 25 SAME, 7 DIFF (6 interval quadratic-program (QP) values, 1 binary64 agreement bound) |
| Timing entries of the list | 35 | measured anew; all differ |
| Interval QPs (Table 1 and follow-up) | 19 | 13 agree in printed discrepancy and status; 6 differ; 16 same status, 3 status changes |
| Angular QPs (Section 4.5) | 70 | 69 same status, 1 status change; none affects Table 4 |
| Dispatch local solver calls | 3852 | all status 0 and feasible, as in SciPy; 3832 with the same iteration count |

`output/VERIFY_REPORT.md` lists all 134 entries with their Rust values.

## 1. Deterministic mathematics

| Item | Rust | Python | Printed | Verdict |
|---|---|---|---|---|
| §4.1 `P*` | 47.39274251104825… | 47.39274251104825… | 47.3927425110 | PASS; relative difference from Python 2.6e-62 |
| §4.1 `rho*` | 123.51456066396609… | same | 123.5145606640 | PASS; 8.8e-62 |
| §4.1 `kappa` | 1.2986322514466161e-3 | same | 0.00129863225145 | PASS; 1.5e-60 |
| §4.1 `lambda` | 1.5561666414964823e-4 | same | 0.000155616664150 | PASS; 1.4e-60 |
| §4.1 `K` | 1.0703837477342859e-4 | same | 1.07038374773e-4 | PASS; 3.2e-62 |
| §4.1 six predictions `K t^(9/2)` | 2.09059e-7, 4.73047e-6, 1.07038e-4, 2.42200e-3, 5.48036e-2, 1.24006 | same | same | PASS (6 of 6) |
| §4.1 budget, `t_pred`, `rho_pred` | 0.0065, 2.4906075488, 121.0239531152 | same | same | PASS |
| §4.2 six `E_ref` (Table 1) | 2.09278e-7, 4.74039e-6, 1.07488e-4, 2.44244e-3, 5.57362e-2, 1.28298 | same | same | PASS; relative differences from Python at most 4.2e-58 |
| §4.2 law errors (%) | −0.105, −0.209, −0.418, −0.837, −1.673, −3.345 | same | same | PASS |
| §4.2 reference endpoints | all seven rows | same | 28.925 and 65.860 for `t=8` | PASS; relative differences from Python at most 2.8e-51 (the Python moment tolerance was 1e-48) |
| §4.2 dual potential samples | 39 per row, all positive, 7 rows; minimum 4.55e-7 at `t=0.25` | minimum values agree to 4e-50 or better | 39 | PASS |
| §4.2 reference root mean square error (RMSE) at `t_pred` | 0.0100525101 | same | 0.0100525101 | PASS |
| §4.3 borderline query | `t`=2.4893851789, predicted 0.00648566, fitted 0.00655391 | same | same | PASS |
| §4.3 screening counts | 6/6, 24/24 and 95/96 agreements; 1 selective fit; 96/96 after selective fitting | same | same | PASS |
| §4.3 dispatch protocol counts | 108 records, 3852 calls | same | same | PASS |
| §4.3 widest correction interval | [28.925174…, 65.860367…] megawatts (MW) | same | [28.925, 65.860] | PASS |
| §4.4 Table 3 exponents | 9/2, 17/6, 13/4 | same | same | PASS |
| §4.4 Table 3 coefficients | `80√5/567`, `7^(5/6)/64 · E_{3,2}`, `(10/3)·120^(1/4) · E_{2,2}` hold to 1e-60 | the Python script covered rows 2 and 3 only | same | PASS; the first row is checked in Rust only |
| §4.4 nested contact data | `kappa`=e, `lambda`=3e | same to 1e-22 (limit of the Python numerical differentiation) | 2.718281828, 8.154845485 | PASS |
| §4.5 `C_D` (Table 4) | 0.211491, 0.0373868, 341.726, 115175 | same (relative differences below 3e-16) | same | PASS |
| §4.5 parameter errors (%) | −0.963, −0.356, −0.129; +0.332, +0.100, +0.033; −7.385, −2.725, −0.988; −25.191, −10.030, −3.740 | same | same | PASS (12 of 12) |
| §4.5 contact data | (4, 15, 8) and (6, 143, 53.1) | same | same | PASS |
| §4.5 checked ranges | 0.1, 0.02, 0.0048 | same | same | PASS |
| §4.5 counterexample | loss `2πt²/19` and the quadratic identity hold numerically at nine parameters | same | same | PASS |
| Figure 1 data | 261 and 361 grid points | maximum relative difference 6e-16 in `C`, `R`, `f`; curvature differs by at most about 1e-17 absolutely near its zero | curves | PASS |

## 2. Interval QPs (Table 1, Section 4.2)

Settings are identical in both languages: Clarabel 0.11.1, gap and feasibility
tolerances `1e-11`, at most 250 iterations, exact mass matrix, 16-point
assembly, 32-point loss and 64-point check. The discrepancy is
`100 (E_QP / E_ref − 1)` and includes the convexity correction.

| t | Nodes | Python status (iterations) | Rust status (iterations) | Python (%) | Rust (%) | Printed | Verdict |
|---:|---:|---|---|---:|---:|---:|---|
| 0.25 | 1025 | Solved (21) | Solved (21) | 3.5317 | 3.5317 | 3.5317 | SAME |
| 0.5 | 1025 | Solved (32) | Solved (32) | 0.15507 | 0.15507 | 0.15507 | SAME |
| 1 | 1025 | Solved (90) | Solved (90) | 0.0069453 | 0.0069453 | 0.0069453 | SAME |
| 2 | 1025 | Solved (28) | AlmostSolved (27) | 0.00042124 | 0.00042377 | 0.00042124 | DIFF: status and third digit |
| 4 | 1025 | AlmostSolved (25) | AlmostSolved (25) | 0.00014401 | 0.00014401 | 0.00014401† | SAME |
| 8 | 1025 | AlmostSolved (23) | AlmostSolved (23) | 0.0012552 | 0.0012552 | 0.0012552† | SAME |
| 0.25 | 2049 | Solved (38) | Solved (38) | 0.22168 | 0.22168 | 0.22168 | SAME |
| 0.5 | 2049 | Solved (25) | Solved (25) | 0.010041 | 0.010041 | 0.010041 | SAME |
| 1 | 2049 | Solved (27) | Solved (27) | 0.00058571 | 0.00058571 | 0.00058571 | SAME |
| 2 | 2049 | AlmostSolved (32) | Solved (34) | 0.00011283 | 0.00010272 | 0.00011283† | DIFF: status and second digit |
| 4 | 2049 | AlmostSolved (28) | AlmostSolved (28) | 0.00020338 | 0.00020338 | 0.00020338† | SAME |
| 8 | 2049 | AlmostSolved (25) | AlmostSolved (28) | 0.044956 | 0.013191 | 0.044956† | DIFF: value, same status |
| 0.25 | 4097 | Solved (30) | Solved (30) | 0.016452 | 0.016452 | 0.016452 | SAME |
| 0.5 | 4097 | Solved (26) | Solved (26) | 0.0041294 | 0.0041294 | 0.0041294 | SAME |
| 1 | 4097 | Solved (29) | AlmostSolved (28) | 0.00034319 | 0.00042554 | 0.00034319 | DIFF: status and value |
| 2 | 4097 | AlmostSolved (34) | AlmostSolved (34) | 0.00019983 | 0.00019983 | 0.00019983† | SAME |
| 4 | 4097 | AlmostSolved (28) | AlmostSolved (28) | 0.00054463 | 0.00054463 | 0.00054463† | SAME |
| 8 | 4097 | AlmostSolved (53) | AlmostSolved (53) | 0.26355 | 0.26357 | 0.26355† | DIFF: fifth digit |
| 8 | 8193 | AlmostSolved (133) | AlmostSolved (133) | 0.40733 | 0.40738 | 0.40733 | DIFF: fifth digit |

Status counts on the 18 Table 1 grids: Python 10 `Solved` and 8
`AlmostSolved`; Rust 9 and 9. All 19 corrected fits pass the sparse and the
stored-node convexity checks in both languages.

Thirteen of the 19 QPs match at printed precision and status. Six differ:

- In the 13 SAME rows the two runs have the same iteration count and the raw
  (uncorrected) losses agree to between 1e-15 and 5e-12 relatively. The
  runs agree closely in both iteration count and raw loss.
- The six DIFF rows are those in which the interior-point iteration ends at
  the limit of binary64 accuracy. In four of them the iteration count changes
  by 1 to 3 and the solver stops at a neighbouring iterate. The raw losses
  still agree to between 8e-13 and 8e-10 relatively. The runs use a Windows
  Python wheel and a native Linux build; the effects of target rounding and
  compiled linear algebra were not measured separately.
- The convexity lift carries the last iterate into the printed discrepancy. The correction is a quadratic lift proportional to the most
  negative nodal second difference of the returned iterate, a quantity of
  size 1e-10 to 1e-5 that depends on the last iterate. At `t=8`, 2049 nodes,
  the Python iterate needed a lift of 5.12e-7 and the Rust iterate 1.51e-7,
  which changes the corrected discrepancy from 0.044956% to 0.013191% while
  the raw losses agree to 7.8e-10.
- At `t=8` with 4097 and 8193 nodes the iteration counts and statuses are
  equal and the raw losses agree to 2e-10; the lift differs in its fourth
  or fifth digit, which moves the fifth digit of the discrepancy.

The lift drives the growing discrepancy at `t=8` under refinement
(0.0012552%, 0.013191%, 0.26357%, then 0.40738% at 8193 nodes), as in Section 4.2.

**Binary64 against the 60-digit references.** Largest relative difference of
the six losses: Python 1.16e-11, Rust 1.27e-11, printed 1.16e-11. **DIFF.**
Both maxima occur at `t=0.25`, where the loss is 2.09e-7 and binary64
quadrature of a difference of nearly equal numbers limits the accuracy. Rust
uses Newton iteration (see [IMPLEMENTATION_NOTES.md](IMPLEMENTATION_NOTES.md));
its endpoint relative difference is 8e-14 against Python's 2e-11. The other five differences are below 2.2e-12.

## 3. Timing (Table 2, Section 4.3)

Rust does not reproduce the paper's measured times—Table 2, 0.652 milliseconds (ms) against 33.017 ms, the 0.520 ms contact calculation and the 32.365 ms difference—from the original Python implementation (CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1, one thread, AMD Ryzen 7 8845HS, Windows 11), recorded in [`data/`](../data/README.md).

Final Table 2 contains the 96-query rows. The final text gives totals for
6 and 24 queries; their preparation/query breakdowns below are supplementary.

Medians of three runs are in milliseconds. Rust used an AMD Ryzen Threadripper
PRO 5975WX, Ubuntu 24.04.5, Rust 1.94.1, Clarabel
0.11.1, one thread; load average 62.41 at the start (64 logical processors,
shared machine).

| Queries | Method | Column | Python (printed) | Rust |
|---:|---|---|---:|---:|
| 6 | Prediction | Preparation / Queries / Total | 0.558 / 0.037 / 0.582 | 0.0081 / 0.0308 / 0.0403 |
| 6 | Moment fit | Preparation / Queries / Total | 1.476 / 2.346 / 3.891 | 0.0912 / 0.3631 / 0.5935 |
| 6 | QP fit | Preparation / Queries / Total | 8.253 / 341.249 / 350.484 | 6.931 / 640.719 / 646.982 |
| 24 | Prediction | Preparation / Queries / Total | 0.465 / 0.044 / 0.513 | 0.0081 / 0.0762 / 0.0842 |
| 24 | Moment fit | Preparation / Queries / Total | 1.187 / 7.911 / 9.070 | 0.3637 / 1.4608 / 1.8245 |
| 24 | QP fit | Preparation / Queries / Total | 8.599 / 1342.498 / 1351.703 | 8.237 / 2589.751 / 2598.141 |
| 96 | Prediction | Preparation / Queries / Total | 0.520 / 0.181 / 0.652 | 0.0074 / 0.2591 / 0.2666 |
| 96 | Moment fit | Preparation / Queries / Total | 1.342 / 31.830 / 33.017 | 0.4576 / 6.0549 / 7.2646 |
| 96 | QP fit | Preparation / Queries / Total | 7.445 / 5106.117 / 5114.609 | 7.083 / 8800.926 / 8807.824 |

| 96-query total range (ms) | Python (printed) | Rust |
|---|---:|---:|
| Prediction | 0.432–1.009 | 0.1614–0.3389 |
| Moment fit | 31.668–34.289 | 5.8614–7.5017 |
| QP fit | 5034.882–5226.300 | 7973.554–9560.712 |

- Prediction and moment fitting are faster in the documented Rust run.
  The contact calculation takes 7.4 microseconds (µs). The
  prediction query time (0.26 ms for 96 queries, 2.7 µs each) covers creation
  of the per-query records, which the protocol includes in the timed interval;
  the formula itself is one multiplication and one power.
- The QP fit is about 1.7 times slower in this Rust run. The runs share
  Clarabel 0.11.1 and differ in implementation, processor, operating system,
  compiler and load; their individual effects were not measured.
- QP statuses of the 378 timed fits: Python 177 `Solved` and 201
  `AlmostSolved`; Rust also 177 and 201. By batch, for 6, 24 and 96 queries Python has 9/9, 36/36 and 132/156
  (`Solved`/`AlmostSolved`), Rust 6/12, 36/36 and 135/153. All 378 corrected fits are convex at the nodes,
  and all 378 moment fits converge, in both languages.

## 4. Dispatch (Section 4.3)

| Item | Rust | Python (SciPy) | Printed | Verdict |
|---|---|---|---|---|
| Records, local calls | 108, 3852 | 108, 3852 | 108, 3852 | PASS |
| Solver status of the 3852 calls | all 0 | all 0 | — | SAME |
| Independently validated feasible calls | 3852 | 3852 | — | SAME |
| Largest independent balance residual | 5.9859e-10 | 5.9858e-10 | — | SAME |
| Unit 1 in all best feasible candidates | 74.99999999999993 to 75.0 MW | 74.99999999999964 to 75.0 MW | 75 MW | SAME |
| Widest correction interval | [28.925, 65.860] MW | same | same | PASS; `P_1`=75 MW lies outside |
| Maximum paired objective change | 3.8521e-8 (at `t=2`) | 3.8528e-8 (at `t=2`) | 3.85e-8 | SAME |
| Maximum paired coordinate change | 7.6983e-4 (at `t=0.5`) | 7.6983e-4 (at `t=0.5`) | below 7.70e-4 | SAME |
| Identity controls (`t=0`, `t=−1`) | 0 and 0 | 0 and 0 | — | SAME |
| Surrogate correction at every best surrogate solution | 0 | 0 | — | SAME |
| Best objective `J` for the eight cases | agree with Python to 8e-11 absolutely (values near 13,400) | — | — | SAME |

Call-by-call comparison with the 3852 saved SciPy records: 3832 calls have the
same iteration count; the largest difference of an optimized objective is
2.6e-6 (on values near 13,500) and the largest coordinate difference is
4.9e-4 MW or thermal megawatts (MWth). Every call reaches the same local
minimum. Kraft's sequential least-squares programming (SLSQP) implementation
reproduces SciPy's behaviour in this experiment; the paper's four dispatch claims hold.

## 5. Angular QPs (Table 4, Section 4.5)

Settings are the original ones (tolerances `1e-12`).

| Item | Rust | Python | Printed | Verdict |
|---|---|---|---|---|
| QP budget, exponential cosine (%) | 98.4152, AlmostSolved | 98.4152, AlmostSolved | 98.415† | SAME |
| QP budget, nested exponential (%) | 100.4525, AlmostSolved | 100.4525, AlmostSolved | 100.453† | SAME |
| QP budget, fourfold (%) | 88.6019, Solved | 88.6019, Solved | 88.602 | SAME |
| QP budget, two-harmonic (%) | 64.9027, Solved | 64.9027, Solved | 64.903 | SAME |
| Largest 2048-to-4096 loss change, added families | 7.3766e-5 | 7.3766e-5 | below 7.4e-5 | SAME |
| Largest corrected-loss difference from the references | 7.6800e-6 | 7.6779e-6 | less than 7.7e-6 | SAME (fourth digit differs) |
| Failed exponential-family runs | 6 `DualInfeasible`, the same six cases | 6 | six | SAME |
| Statuses of all 70 QPs | 69 as in Python | — | — | 1 DIFF |

Of the 70 QPs, 61 have the Python status and iteration count, and 8 have the
Python status with a different iteration count (by 1, 1, 1, 1, 1, 1, 2 and
10). One case changes status: exponential cosine, `t=0.1`, 8192 nodes, from
`Solved` (32 iterations) to `AlmostSolved` (30 iterations); its raw loss
changes by 4.6e-9 relatively. This case is a supplementary run. Over all 64 accepted fits the raw losses agree with Python to 4.6e-9
or better, and to 2e-11 or better in the other 63 fits.

## 6. What `verify` reports

`output/VERIFY_REPORT.md`: 134 entries processed, 0 failed checks. The 32 solver-dependent
entries are reported with their values; of these, 7 differ from the printed
value (identifiers 36, 37, 38, 44, 45, 46 and 47 in Section 2) and 25
agree. The 35 timing entries are measurements. The additional checks (27
timing trials, 1134 timed query records, 95-of-96 agreement, one selective
fit, 96-of-96 selective agreement, complete timing records, the three Table 3
laws, and the output inventory of 298 JavaScript Object Notation (JSON) artifacts with
comma-separated value (CSV) companions) pass.
