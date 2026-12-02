# Contact, affine references, and Table 3 implementation

We compute every result from decimal model parameters, root solves and integrals.

Original source correspondence

- `02_sec5-1_contact_constants/FINAL_MATH_CHECKS.py`
- `02_sec5-1_contact_constants/MATH_CHECKS.py`
- `04_sec5-3_table1_validation/reference_60digit/compute_dispatch_reference.py`
- `08_sec6-1_table3_sec6-2_eq21/check_examples.py`
- The matching revision's `theorem1-loss-examples-20261013/check_examples.py`

The source reference script imports only `pathlib`, `json`, and `mpmath`; the
contact script uses Python's decimal arithmetic. Rust adds the exponential interval target from the manuscript's Table 3
to the saved script's checks.

## Arithmetic and algorithm choices

`hp.rs` uses `astro-float = 0.9.6`. Its application programming interface (API) is an `F` wrapper with
decimal parsing, all four arithmetic operators, elementary functions, cached
Gauss-Legendre quadrature, a damped two-variable Newton solve, and scalar
bisection. Decimal constants are parsed at working precision. Quadrature
roots use binary64 initial guesses and then arbitrary-precision Newton
refinement. Working precision is the requested decimal precision converted to
bits, plus 64 guard bits, rounded upward to a 64-bit boundary. Output strings include guard digits at working precision; per-digit error
bounds are uncomputed.

The API signatures were checked against the versioned primary documentation:
[BigFloat 0.9.6](https://docs.rs/astro-float/0.9.6/astro_float/struct.BigFloat.html)
and [Consts 0.9.6](https://docs.rs/astro-float/0.9.6/astro_float/struct.Consts.html).
The code compiled against these APIs without changes.

`contact.rs` requests 80 decimal digits and takes the source's 16 analytic
Newton steps for `A'B-AB'=0`. It uses the library's trigonometric functions in
place of the source's 160-term sine/cosine Taylor sums. It computes the inverse
prediction from the same contact coefficient, with a forward-substitution
residual in the output.

`references.rs` requests 60 decimal digits. It retains the source's
center/log-half-width parameterization, two residual moments, curvature-root
initialization, slope-jump checks, integrated squared loss, and all 39 interior
dual-potential samples. It uses 64-node Gauss-Legendre integration, checked with
96 nodes, in place of `mpmath.quad`'s adaptive quadrature. Its moment solve uses
absolute tolerance `1e-68`, compared with the source's `1e-48`. All 39 sample coordinates and values are
written out. Positive samples provide numerical witnesses at the sampled points. Outside curvature is additionally sampled on 513 points per side.

`table3.rs` requests 70 decimal digits. Taylor arithmetic through degree eight
computes spatial derivatives, and dual coefficients compute the first
parameter derivative. This replaces `mpmath.diff` while preserving the actual
target expressions. The squared model loss is integrated from its polynomial
coefficients using the exact balance identity `b^(2m)=(2m+3)/3`.

## Output mapping

Paths below are relative to `output/`, unless `PCFL_OUTPUT_DIR` is set. Every JavaScript Object Notation (JSON) file has a comma-separated value (CSV)
companion written by the shared output module.

| Number or diagnostic | Output and JSON pointer |
|---|---|
| Contact point and price | `contact/contact.json`: `/P_star`, `/rho_star` |
| Contact coefficients | `contact/contact.json`: `/kappa`, `/lambda`, `/K` |
| Contact residuals | `contact/contact.json`: `/q_residual`, `/q_P_residual` |
| Six pre-fit loss predictions | `contact/predictions-before-fitting.json`: `/rows/0..5/predicted_integrated_loss` |
| Integral budget and inverse prediction | `contact/inverse.json`: `/rmse_budget_to_integral`, `/t_pred_at_budget`, `/rho_pred_at_budget` |
| Reference losses and Table 1 law errors | `references/reference-results.json`: `/rows/0..5/reference_integrated_loss`, `/rows/0..5/prediction_relative_percent` |
| Reference at the predicted budget | `references/reference-results.json`: `/rows/6` |
| Reference endpoints | `references/reference-results.json`: `/rows/i/left`, `/rows/i/right` |
| 39 interior samples | `references/reference-results.json`: `/rows/i/dual_samples`, `/rows/i/dual_sample_count` |
| Minimum interior sample | `references/reference-results.json`: `/rows/i/minimum_sampled_dual` |
| Quadrature agreement | `references/reference-results.json`: `/rows/i/quadrature_relative_change_64_to_96` |
| Original three arithmetic check rows | `table3/checks.json`: `/checks/0..2` (polynomial, cosh, nested) |
| All three interval Table 3 rows | `table3/checks.json`: `/table3_rows/0..2` (exponential, polynomial, cosh) |
| Table 3 full coefficients | `table3/checks.json`: `/table3_rows/i/full_leading_coefficient` |
| Nested contact data and other loss exponents | `table3/checks.json`: `/checks/2/kappa`, `/checks/2/lambda`, `/checks/2/other_losses` |

The reference file also exposes `P_star`, `rho_star`, `kappa`, `lambda_`, and `K`
at top level, matching the saved source schema used by the other modules. The
legacy `NUMBER_CHECKS.json` section labels 5.1, 5.2, 5.3, and 6.1 map to the
renumbered manuscript sections handled here.

## Recorded validation

The Rust files were first built and run on 2026-12-01 (Rust 1.94.1, Linux).
The seven reference rows agree with the saved Python references to at least
57 significant digits in the loss and 50 in the endpoints, and all 39 dual
samples of every row are positive. See [COMPARISON.md](../COMPARISON.md).
