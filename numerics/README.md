# Numerical programs

This folder computes every numerical item in §4.1–4.5 and Figure 1 of the paper.
It provides contact constants, loss predictions, continuous-fit references, convex quadratic programs (QPs), query timings, screening decisions, seven-unit dispatch, and the interval and angular examples.
Each result is written as JavaScript Object Notation (JSON) with a comma-separated value (CSV) companion.

## Build and run

Run from `numerics/` with Rust installed.

```sh
cargo build --release --locked
cargo test --release --locked
cargo run --release --locked --bin run_all
```

The toolchain file selects Rust 1.94.1, and `Cargo.lock` fixes the dependency versions.
Cargo downloads all dependencies on the first build.
The documented Linux build passed all 25 unit tests and completed the full workload.
`run_all` writes `output/VERIFY_REPORT.md` and returns a nonzero status if a computation or required check fails.
Set `PCFL_OUTPUT_DIR` to use a fresh output directory.

## Paper items and outputs

Paths below are relative to `output/`; filenames in each row share the first path's directory.
Runtimes describe the documented serial Rust run.

| Paper item | Binary | Main output | Runtime |
|---|---|---|---:|
| §4.1 contact and predictions; §4.2 budget inverse | `contact` | `contact/contact.json`, `predictions-before-fitting.json`, `inverse.json` | <1 s |
| §4.2 / Table 1 references | `references` | `references/reference-results.json` | 7 s |
| §4.2 / Table 1 refinement and follow-up | `qp_refinement` | `qp_refinement/refinement.json`, `refinement-followup.json`, `patch-validation.json` | 3 s |
| §4.3 / Table 2 timing | `timing` | `timing/summary.json`, `timing-trials.json`, `timing-queries.json`, `machine.json` | 38 s |
| §4.3 screening | `screening` | `screening/summary.json`, `selective-queries.json` | <1 s |
| §4.3 seven-unit dispatch | `dispatch` | `dispatch/dispatch-summary.json`, `record-index.json`, batch records | 2 s |
| §4.4 / Table 3 interval examples | `table3` | `table3/checks.json` | <1 s |
| §4.5 / Table 4 angular examples | `angular` | `angular/references.json`, `table4.json`, `qp_results.json`, `representation.json` | 2.5 min |
| Figure 1 objective and curvature | `figure1` | `figure1/target_curves.json`, `curvature_zoom_curves.json` | <1 s |
| Numerical checks | `verify` | `VERIFY_REPORT.md`, `verify/checks.json` | 2 s |
| All items above | `run_all` | All outputs above | 3.5 min |

Run one binary with `cargo run --release --locked --bin NAME`.
Dependency order and output formats are described in [IMPLEMENTATION_NOTES.md](IMPLEMENTATION_NOTES.md).

## Relation to the printed numbers

- Every deterministic number reproduces at printed precision (**67/67**).
- For Table 1 and its follow-up, **13 of 19 QPs** have identical printed discrepancies and statuses. Six differ in their last digits or status: the solver stops at binary64 accuracy, and the convexity lift carries the last iterate into the printed digits. The binary64 cross-check is **1.27e-11**, against the printed **1.16e-11**.
- The dispatch claims hold across **108 records and 3852 local calls**: unit 1 remains at 75 megawatts (MW), the maximum paired objective change rounds to **3.85e-8**, and coordinate changes stay below **7.70e-4** MW or thermal megawatts. Table 4 also agrees at printed precision.
- Rust does not reproduce the paper's measured times—Table 2, 0.652 milliseconds (ms) against 33.017 ms, the 0.520 ms contact calculation and the 32.365 ms difference—from the original Python implementation (CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1, one thread, AMD Ryzen 7 8845HS, Windows 11), recorded in [`data/`](../data/README.md).

The saved [verification report](output/VERIFY_REPORT.md) and [COMPARISON.md](COMPARISON.md) give the results of the completed run on 2026-12-01.

## Test machine

| Item | Value |
|---|---|
| Central processing unit (CPU) | AMD Ryzen Threadripper PRO 5975WX, 32 cores, 64 logical processors |
| Operating system | Ubuntu 24.04.5 Long Term Support (LTS), Linux 7.0.0-43-generic, x86_64 |
| Rust | rustc 1.94.1, Cargo 1.94.1 |

Timing runs retain machine metadata in `output/timing/machine.json`.

## Further details

- [IMPLEMENTATION_NOTES.md](IMPLEMENTATION_NOTES.md) gives numerical methods, dependencies, execution options and original environments.
- [COMPARISON.md](COMPARISON.md) gives the printed values and numerical differences.
- [notes/](notes/) gives interval, angular and dispatch details.
