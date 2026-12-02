# Metadata changes

The archive preserves every numerical token in its JavaScript Object Notation (JSON) records and every byte of its comma-separated value (CSV) files and compressed NumPy array archives (NPZ). We changed 20 paths and 43 terminology strings or keys, listed below.

## Privacy redactions

Private paths become `<redacted-path>`. Fields within JSON strings are marked as embedded JSON.

| Archive file | Field | Replacement |
|---|---|---|
| `4.3_timing_screening/machine.json` | `/executable` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/deps` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Build Dependencies/blas/include directory` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Build Dependencies/blas/lib directory` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Build Dependencies/blas/pc file directory` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Build Dependencies/lapack/include directory` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Build Dependencies/lapack/lib directory` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Build Dependencies/lapack/pc file directory` | `<redacted-path>` |
| `4.3_timing_screening/machine.json` | `/numpy_config [embedded JSON]/Python Information/path` | `<redacted-path>` |
| `figure1/provenance.json` | `/source_sha256/predictions/path` | `<redacted-path>` |
| `figure1/provenance.json` | `/source_sha256/references/path` | `<redacted-path>` |
| `figure1/provenance.json` | `/source_sha256/qp/path` | `<redacted-path>` |
| `figure1/provenance.json` | `/source_sha256/model/path` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/metadata/dependencies` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/fourfold_fine.json` | `/metadata/dependencies` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/fourfold_primary.json` | `/metadata/dependencies` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/nested_fine.json` | `/metadata/dependencies` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/nested_primary.json` | `/metadata/dependencies` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/twoharmonic_fine.json` | `/metadata/dependencies` | `<redacted-path>` |
| `4.5_table4/three_added_families/qp_baseline/twoharmonic_primary.json` | `/metadata/dependencies` | `<redacted-path>` |

## Witness terminology

The table quotes the archived witness terminology and gives renamed keys in the field column. Status codes and evidence qualifications are preserved.

| Archive file | Field | Replacement text or key |
|---|---|---|
| `4.1_contact/MATH_CHECKS.json` | `/kind` | Existing-formula arithmetic verification; numeric moment values are not interval witnesses. |
| `4.2_table1/qp_refinement/SAVED_NODE_VERIFICATION.json` | `/scope` | provides a witness for convexity of stored piecewise-linear functions only; does not provide a witness for optimality or quadrature loss. |
| `4.2_table1/reference_60digit/reference-results.json` | `/status` | computed high-precision affine-patch reference; moment, convexity and sampled dual checks; not an interval witness |
| `4.5_table4/exponential_cosine/independent_reference.json` | `/metadata/status` | numerical evidence; not a rigorous interval witness |
| `4.5_table4/exponential_cosine/law_results.json` | `/status` | numerical evaluation of manuscript formulas; not finite-t interval witnesses |
| `4.5_table4/exponential_cosine/qp_baseline/all_results.json` | `/metadata/evidence_status` | computational-evidence; no full-class or rigorous interval witness |
| `4.5_table4/exponential_cosine/qp_baseline/budget_results.json` | `/metadata/evidence_status` | computational-evidence; no full-class or rigorous interval witness |
| `4.5_table4/exponential_cosine/qp_baseline/fine_results.json` | `/metadata/evidence_status` | computational-evidence; no full-class or rigorous interval witness |
| `4.5_table4/exponential_cosine/qp_baseline/representative_results.json` | `/metadata/evidence_status` | computational-evidence; no full-class or rigorous interval witness |
| `4.5_table4/exponential_cosine/qp_baseline/small_t_results.json` | `/metadata/evidence_status` | computational-evidence; no full-class or rigorous interval witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/metadata/node_lift_claim` | All recorded lifted node constraints are numerically positive. No interval or full-function-class optimality witness is asserted. |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/0/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/1/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/2/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/3/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/4/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/5/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/6/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/7/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/8/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/9/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/10/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/selected_finest/11/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/0/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/1/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/2/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/3/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/4/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/5/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/6/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/7/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/8/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/9/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/10/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/all_results.json` | `/mesh_comparisons/11/estimate_has_no_interval_witness [key]` | estimate_has_no_interval_witness |
| `4.5_table4/three_added_families/qp_baseline/fourfold_fine.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/qp_baseline/fourfold_primary.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/qp_baseline/nested_fine.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/qp_baseline/nested_primary.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/qp_baseline/twoharmonic_fine.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/qp_baseline/twoharmonic_primary.json` | `/metadata/evidence_status` | computational-evidence; no interval witness and no strict full-class optimality witness |
| `4.5_table4/three_added_families/reference/reference_results.json` | `/metadata/method` | exact cap balance and projection dual witness; numerical integrations are not interval witnesses |

## Archive headers

Tar owner names are empty; owner identifiers and timestamps are zero. The gzip source filename is empty and its timestamp is zero. Run records are unchanged.
