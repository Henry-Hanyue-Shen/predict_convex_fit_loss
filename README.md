# Predicting Convex-Fitting Loss Near Critical Multiobjective Preferences

Henry H. Shen and Pavel B. Dubovski. *Predicting Convex-Fitting Loss Near Critical Multiobjective Preferences*. Evolutionary Multi-Criterion Optimization (EMO 2027), Springer Lecture Notes in Computer Science.

- [`lean/`](lean/) — Lean 4 proofs.
- [`numerics/`](numerics/) — Rust programs and comparisons.
- [`data/`](data/) — Original runs, figures and source map.

The theorems and deductions of the paper are formalized in `lean/` with the assistance of large language models. Released under the MIT + NO CLAUDE License (MITNC-1.0) ([`LICENSE`](LICENSE)).

## Quick start

```sh
cd numerics
cargo run --release --locked --bin run_all
```

![Predicted and 60-digit reference losses](data/figures/fig_table1_predictions.png)
Predictions underestimate reference losses by 0.105–3.345%.

The Rust programs do not reproduce the measured times in the paper: Table 2, 0.652 milliseconds (ms) against 33.017 ms, the 0.520 ms contact calculation and the 32.365 ms difference. Those times come from the original Python implementation (CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1, one thread, AMD Ryzen 7 8845HS, Windows 11), whose records are in `data/`.
