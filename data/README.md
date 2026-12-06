# Original run data

This folder holds the original run data, figures and source map. [`original_runs.tar.gz`](original_runs.tar.gz) holds 313 files: 216 JavaScript Object Notation (JSON) files, 8 comma-separated value (CSV) files and 89 compressed NumPy array archives (NPZ).
The archive is 7,925,154 bytes; [SHA256SUMS.txt](SHA256SUMS.txt) records its Secure Hash Algorithm 256-bit (SHA-256) checksum.

## Archive layout

| Folder | Paper item | Contents | Files |
|---|---|---|---:|
| `4.1_contact/` | §4.1; §4.2 inverse | Contact constants and arithmetic checks | 3 |
| `4.1_predictions/` | §4.1; Table 1 | Predictions recorded before fitting | 1 |
| `4.2_table1/` | §4.2 / Table 1 | 60-digit references, binary64 checks, 19 quadratic programs (QPs), node arrays | 26 |
| `4.3_timing_screening/` | §4.3 / Table 2 | Summary, 27 trials, 1134 query records and machine metadata | 7 |
| `4.3_dispatch/` | §4.3 | Model data, summaries and 108 records in three batches | 113 |
| `figure1/` | Figure 1 | Objective and curvature curves with provenance | 3 |
| `4.4_table3/` | §4.4 / Table 3 | Derivative and loss-exponent checks | 1 |
| `4.5_table4/` | §4.5 / Table 4 | Four angular families, references, 70 QPs and node arrays | 159 |

## Extract and build figures

From the repository root, use Python 3.12 or later to verify, extract, generate CSV files and check printed values.

```powershell
python data/figures/make_figure_data.py --extract
Get-FileHash data/original_runs.tar.gz -Algorithm SHA256
Get-Content data/SHA256SUMS.txt
.\data\figures\build.ps1
```

Alternatively, verify with `(cd data && sha256sum -c SHA256SUMS.txt)`. Building needs MiKTeX (`pdflatex`, `pgfplots`, `standalone`) and `pdftoppm`; outputs are Portable Document Format (PDF) and Portable Network Graphics (PNG) at 150 dots per inch.

## Figure gallery

[Overview and reconstructed Tables 1–4](figures/DATA_OVERVIEW.pdf) · [Value checks](figures/VALUE_CHECKS.md)

<p><img src="figures/fig_figure1.png" width="700" alt="Cost–emission objective and curvature near contact"><br>Figure 1 — Objective and curvature at three displacements from the threshold.</p>

<p><img src="figures/fig_table1_predictions.png" width="700" alt="Predicted and reference losses for six displacements"><br>Table 1 — Six predictions follow the 60-digit reference losses.</p>

<p><img src="figures/fig_table1_error.png" width="700" alt="Signed relative prediction error and the linear guide"><br>Table 1 — Signed error follows the empirical −0.418t percent line.</p>

<p><img src="figures/fig_qp_refinement.png" width="700" alt="Corrected quadratic-program discrepancy by node count and solver status"><br>Table 1 — Refinement retains all 19 outcomes and their original statuses.</p>

<p><img src="figures/fig_timing.png" width="700" alt="Original median total time for three methods and query counts"><br>Table 2 — Original median timings for 6, 24 and 96 queries.</p>

<p><img src="figures/fig_screening.png" width="700" alt="Screening decisions for all 96 queries and a zoom around the budget"><br>§4.3 — One query crosses the 0.0065 budget differently under prediction and fitting.</p>

<p><img src="figures/fig_dispatch.png" width="700" alt="Unit-1 power against correction intervals and paired objective-change distribution"><br>§4.3 — Unit 1 remains at 75 megawatts, outside the correction intervals.</p>

<p><img src="figures/fig_table4.png" width="700" alt="Angular parameter errors at the three recorded budgets"><br>Table 4 — Four angular families at the printed budgets 10⁻⁶, 10⁻⁸ and 10⁻¹⁰.</p>

## Original environment

| Runs | Recorded environment |
|---|---|
| Contact and interval references | Python Decimal at 80 digits; mpmath at 60 digits; machine and patch versions unrecorded |
| Binary64 interval fits, timing and screening | CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1; one thread; AMD Ryzen 7 8845HS; Windows 11 |
| Dispatch and Table 3 | Python/SciPy sequential least-squares programming (SLSQP); mpmath at 70 digits for Table 3; machine details unrecorded |
| Angular references and QPs | Python 3.12.3 or 3.12.11 for references, 60/90-digit and independent binary64 checks; Windows 11 for QPs using the interval software versions above |
| Figure 1 | Python standard library and binary64; machine and version unrecorded |

Rust does not reproduce the paper's measured times—Table 2, 0.652 milliseconds (ms) against 33.017 ms, the 0.520 ms contact calculation and the 32.365 ms difference—from the original Python implementation (CPython 3.12.14, NumPy 2.5.4, SciPy 1.18.1, Clarabel 0.11.1, one thread, AMD Ryzen 7 8845HS, Windows 11), recorded here.
[`NUMBER_MAP.md`](NUMBER_MAP.md) maps printed numbers; [implementation notes](../numerics/IMPLEMENTATION_NOTES.md#original-archive-and-environments) detail the environments.

## Metadata changes

[`REDACTIONS.md`](REDACTIONS.md) records 20 path redactions, 43 terminology edits and neutral archive headers; numbers, array and CSV bytes, result timestamps, measured times and statuses are unchanged.
