# Claim map: paper statement → Lean

Paper: *Predicting Convex-Fitting Loss Near Critical Multiobjective Preferences* (EMO 2027).
Numbering is that of the final paper. All Lean names are in namespace `PredictConvexFitLoss`; files are
in `PredictConvexFitLoss/`.

Status values:
- **proved**: complete proof, axioms `propext`, `Classical.choice`, `Quot.sound` only;
- **definition**: a definition, nothing to prove;
- **cited**: a result the paper takes from the literature (not a deduction of the paper);
- **numerical**: a decimal value, solver output, timing or fitted number (not formalized by design);
- **not formalized**: a deduction of the paper without a Lean proof.

`~` means "ratio tends to 1 as `t → 0+`".

## Section 2. Preliminaries

| Paper statement | Lean | File | Status |
|---|---|---|---|
| eq. (1), `E_2(a)`, class `C(I)` | `E2`, `sqLoss`, `convexClass` | `Theorem1.lean` | definition |
| eq. (2), `E_{W,2}(a) ≥ E_2(a)` | `restricted_loss_ge`, `E2_le_restricted`; extended-real: `restricted_ge_ennreal`, `restricted_loss_ge_lintegral` | `TextDeductions.lean` | proved (real-valued form needs `W ∩ C(I)` nonempty; extended-real form needs nothing) |
| eq. (3), recentering | used directly in the worked example (`chp_contactHyp`) | `ValidationDeductions.lean` | definition |
| eq. (4), contact assumptions with uniform remainder | `ContactHyp`, `ContactExpansion` | `Theorem1.lean`, `ClosedForms.lean` | definition |
| "κ = −∂_t q_t(0)\|_{t=0}" | `kappa_eq_neg_deriv` | `TextDeductions.lean` | proved |
| "λ = q_0^{(2m)}(0)/(2m)!, with all lower spatial derivatives through order 2m−1 zero" | `spatial_derivs_at_contact`, `lam_eq_limit`, `ContactHyp.contact_coefficients` | `TextDeductions.lean` | proved (`q_0` of class `C^{2m}` at 0) |

## Section 2.1. The common normalized problem

| Paper statement | Lean | File | Status |
|---|---|---|---|
| "The curvature deficit has width of order t^{1/(2m)}" | `deficit_width` | `TextDeductions.lean` | proved |
| eq. (5), scales `σ, α, r_t, d_t` | `sigma`, `alpha`, `rScale`, `dScale` | `ClosedForms.lean` | definition |
| eq. (6), `g_t → ψ_m` in `C²_loc`; `g_t'' → 2(m+1)[(2m+1)z^{2m}−1] = ψ_m''`; values and first derivatives vanish at 0 | `normalized_tendsto_C2`, `normalized_C2_bound`, `normalized_hasDeriv`, `normalized_zero`, `hasDerivAt_psi`, `hasDerivAt_psiD1` | `TextDeductions.lean` | proved |
| `ψ_m`, `S_p`, eq. (7), eq. (8) | `psi`, `Sp`, `balance`, `bMax`, `psiStar`, `modelLoss` | `Lemma1.lean` | definition |
| Lemma 1, first sentence: (7) has exactly one solution | `balance_existsUnique` | `Lemma1.lean` | proved |
| Lemma 1, second sentence: `ψ*_m` minimizes, minimum `E_{m,p}` | `lemma1_minimizer`, `psiStar_convexOn`, `psiStar_loss`, `modelLoss_le` | `Lemma1.lean` | proved |
| Lemma 1, whole statement | `lemma1` | `Lemma1.lean` | proved |
| Lemma 1 proof, "Strict convexity of this loss gives uniqueness" | `lemma1_unique` | `TextDeductions.lean` | proved |

## Section 3. The contact law

| Paper statement | Lean | File | Status |
|---|---|---|---|
| Theorem 1, eq. (9) | `theorem1` | `Theorem1.lean` | proved |
| Theorem 1, `b_{m,2} = ((2m+3)/3)^{1/(2m)}` | `b2`, `b2_mem`, `b2_balance`, `balance_two_eq_zero_iff` | `ClosedForms.lean` | proved |
| Theorem 1, eq. (10) | `theorem1_ninehalf`, `coeff_ninehalf` | `Theorem1.lean`, `ClosedForms.lean` | proved |
| Theorem 1, last sentence (chord is feasible and attains the leading loss) | `theorem1_chord`, `chordRepl_convex` | `Theorem1.lean`, `Theorem1Lemmas.lean` | proved |
| Proof, Step 4: `E_{1,2} = (1280/5103)√(5/3)` | `modelLoss_one_two` | `ClosedForms.lean` | proved |
| Power of `t`: `r_t d_t² = α²σ t^{2+5/(2m)}` | `scale_product` | `ClosedForms.lean` | proved |
| Remark after Theorem 1: separated contacts with the same `m`, "their leading coefficients add" | `theorem1_multi`, `theorem1_multi_ninehalf` | `Theorem1MultiContact.lean` | proved (also: the disjoint chords are feasible and attain the leading loss) |
| Workflow: "The inverse t_pred = (ε/C)^{1/ν} estimates the budget boundary" | `budget_boundary`, `budget_le_iff` | `TextDeductions.lean` | proved |

## Section 3.1. Directional fits and other loss exponents

| Paper statement | Lean | File | Status |
|---|---|---|---|
| eq. (11), support function, class `H` | `supportFn`, `supportClass`, `supportFn_exists_max`, `supportClass_nonneg`, `supportClass_periodic`, `supportFn_continuous` | `SupportFunctions.lean`, `Theorem2Lemmas.lean` | definition / proved |
| "continuous members are characterized by h ≥ 0 and Lh ≥ 0 as a measure" | — | — | cited |
| "For smooth h, this is the pointwise inequality h''+h ≥ 0" | `mem_supportClass_of_smooth` (sufficiency), `supportClass_L_nonneg_of_smooth` (necessity) | `PiecewiseSupport.lean`, `PotentialWitnesses.lean` | proved |
| "piecewise-smooth functions also require nonnegative derivative jumps" | `mem_supportClass_of_PW` (piecewise `C²`, `h''+h ≥ 0` on pieces, upward jumps ⇒ `h ∈ H`) | `PiecewiseSupport.lean` | proved (sufficiency, the direction the paper uses) |
| "the homogeneous function H(x) = ‖x‖h(θ) is convex in the two Cartesian inputs" | `support_homogeneous_convex` | `TextDeductions.lean` | proved |
| Theorem 2, eq. (12) | `theorem2` | `Theorem2.lean` | proved |
| Proof, Step 1: chart, `G_t'' = q_t(arctan x)/(1+x²)^{3/2}`, convergence to `ψ_m` | `chart`, `chart_second_deriv`, `chart_remainder`, `chart_contactHyp`, `chart_control` | `SupportFunctions.lean`, `Theorem2Lemmas.lean` | proved |
| Proof, Step 2: the patch `A cos θ + B sin θ` is the chord in the chart and is feasible in `H` | `replacement_interp`, `chart_replacement_endpoints`, `sineRepl_mem_supportClass`, `sineRepl_feasible` | `SupportFunctions.lean`, `SupportMembership.lean`, `Theorem2.lean` | proved |
| Proof, Step 3: exact loss of the replacement | `angular_change_of_variables`, `sineRepl_loss`, `angular_upper` | `SupportFunctions.lean`, `Theorem2Lemmas.lean` | proved |
| Proof, Step 4: lower bound; "every support function becomes convex in the chart" | `chart_convexOn_of_mem_supportClass`, `angular_lower`, `theorem2_lower` | `SupportFunctions.lean`, `Theorem2Lemmas.lean`, `Theorem2Bounds.lean` | proved |
| Power of `t`: `r_t d_t^p = α^p σ t^ν` | `scale_product_rpow` | `SupportFunctions.lean` | proved |
| Remark after Theorem 2: separated contacts of orders `2m_j`, `E_p(t) = Σ_j C_j t^{ν_j} + o(Σ_j t^{ν_j})` | `theorem2_multi` | `Theorem2MultiContact.lean` (with `Theorem2MultiContactBounds.lean`, `PiecewiseSupport.lean`, `MultiPatch.lean`) | proved (also: the simultaneous sine replacement is feasible and attains the leading loss) |

## Section 3.2. Prescribed representations

| Paper statement | Lean | File | Status |
|---|---|---|---|
| Invertible change of basis preserves the function, the achievable fits and the loss | `basis_change`, `representable_basis_change`, `restricted_loss_basis_change` | `Representations.lean` | proved |
| `W_1 ⊂ W_2 ⇒ E_{W_2,2} ≤ E_{W_1,2}`, infimum over the empty set `= +∞` | `span_mono_ennreal`, `span_mono_lintegral` (real-valued: `span_mono`, `span_mono_sq`) | `Representations.lean` | proved |
| Proposition 1, eq. (13) | `transfer`, `integral_rpow_abs_add_le` | `Proposition1.lean` | proved |
| "For (10), the required feasible approximation error is o(t^{9/4})" | `transfer_ninehalf`, `schedule_exponent` | `TextDeductions.lean`, `GridSchedule.lean` | proved |
| "nodal interpolation of the convex chord construction remains convex" | `plInterp_convex` | `GridSchedule.lean` | proved |
| "its two slope jumps are O(t^{3/2})" | `chord_jump_bound` | `GridSchedule.lean` | proved |
| Interpolation errors `O(Δ²)` and `O(t^{3/2}Δ^{3/2})` in the square-integral norm | `interp_error_bound` | `GridSchedule.lean` | proved |
| "Thus Δ = o(t^{9/8}) is a sufficient refinement schedule for (13)" | `schedule_arith`, `grid_transfer` | `GridSchedule.lean` | proved (`grid_transfer`: the restricted loss on the grid follows the law (10)) |
| "Condition (13) cannot be dropped ... a fixed span whose exponent changes to 2" | `cex_exponent_change`, `cex_not_ninehalf` | `MultiContactExamples.lean`, `ValidationDeductions.lean` | proved |
| Fixed-input coefficient form: convexity of `h_c` ⇔ `aᵀc ≥ 0` for every pair and fraction | `cone_iff`, `cone_forall_iff_convexOn` | `Representations.lean` | proved |
| "Integrated squared error is quadratic in c" | `sqError_quadratic` | `TextDeductions.lean` | proved |
| Piecewise linear: nondecreasing consecutive slopes ⇔ convex | `pl_convex_iff` | `Representations.lean` | proved |

## Section 4.1. Worked example

| Paper statement | Lean | File | Status |
|---|---|---|---|
| eq. (14), the model | `costChp`, `emisChp`, `fChp` | `CostEmissionExample.lean` | definition |
| `0.042(P−10) ∈ [0, 2.73]`; the absolute value can be dropped; `f_ρ` smooth on `[10,75]` | `chp_arg_range`, `chp_range_lt_pi`, `chp_abs_sin`, `fChp_eq_smooth` | `CostEmissionExample.lean` | proved |
| eq. (15), curvature | `chp_curvature`, `chp_curvature_smooth` | `CostEmissionExample.lean` | proved |
| `∂_P² q > 0` for `ρ > 0`; `q` strictly convex in `P` | `chp_d2q`, `chp_d2q_pos`, `chp_q_strictConvexOn` | `CostEmissionExample.lean` | proved |
| "a unique interior minimum at the threshold" (uniqueness, strict positivity elsewhere) | `chp_contact_unique`, `chp_q_pos_of_contact`, `chp_q_eq_zero_iff_of_contact` | `ValidationDeductions.lean` | proved |
| eq. (16), decimal values of `P_*`, `ρ_*` (and hence existence of the contact) | hypothesis `IsChpContact` | `ValidationDeductions.lean` | numerical |
| "Since q increases with ρ, the nonconvex displacement is t = ρ_* − ρ > 0" | `chp_q_strictMono`, `chp_q_neg_below`, `chp_q_nonneg_above`, `chp_convexOn_above` | `CostEmissionExample.lean`, `ValidationDeductions.lean` | proved |
| Contact expansion with `κ = ∂_ρ q`, `λ = ½∂_P² q` | `chp_kappa`, `chp_lambda`, `chp_contact_expansion` | `CostEmissionExample.lean`, `ValidationDeductions.lean` | proved |
| eq. (17), decimal values of `κ`, `λ` | — | — | numerical |
| "completing the hypotheses of Theorem 1" | `chp_contactHyp` | `ValidationDeductions.lean` | proved (for any contact `(P_*, ρ_*)`) |
| eq. (18), "Theorem 1 states E(ρ_*−t)/(K t^{9/2}) → 1" | `chp_prediction_law`, `EChp`, `EChp_eq_E2` | `ValidationDeductions.lean` | proved (for any contact; `K` as a formula in `P_*, ρ_*`) |
| eq. (18), decimal value of `K`; Table 1; Fig. 1 | — | — | numerical |
| RMSE `= √(E/65)`; budget `65(0.01)² = 0.0065` | `rmse_budget_iff`, `rmse_budget_value` | `ValidationDeductions.lean` | proved |
| `t_pred`, `ρ_pred`, reference RMSE at the predicted threshold | — | — | numerical |

## Section 4.2. Independent validation

| Paper statement | Lean | File | Status |
|---|---|---|---|
| eq. (19), residual-moment equations; the double integral of the residual is a potential vanishing to first order at both ends | `moment_potential` | `PotentialWitnesses.lean` | proved |
| "Positive joining slope jumps and nonnegative curvature outside the interval test feasibility" | `chordRepl_convex` | `Theorem1Lemmas.lean` | proved |
| "For an exactly nonnegative potential, the argument of Lemma 1 proves optimality" | `interval_potential_witness`, `convex_pairing_nonneg` | `PotentialWitnesses.lean` | proved |
| Reference values, QP runs, statuses, discrepancies | — | — | numerical |

## Section 4.3. Query cost, screening and dispatch

| Paper statement | Lean | File | Status |
|---|---|---|---|
| "Under \|Ê/E − 1\| ≤ δ < 1, the loss lies in [Ê/(1+δ), Ê/(1−δ)]" and the resulting classification | `loss_interval_of_relErr`, `screen_below`, `screen_above` | `ValidationDeductions.lean` | proved |
| Table 2, timings, classification counts, dispatch runs | — | — | numerical |

## Section 4.4. Other contact orders and loss powers

| Paper statement | Lean | File | Status |
|---|---|---|---|
| Table 3, row 1: curvature, contact data, positivity, law `(80√5/567) t^{9/2}` | `table3_row1_curvature`, `table3_row1_contact`, `table3_row1_pos`, `table3_row1_law` | `ExampleTargets.lean`, `Table3.lean` | proved |
| Table 3, row 2: law `(7^{5/6}/64) E_{3,2} t^{17/6}` | `table3_row2_curvature`, `table3_row2_contact`, `table3_row2_pos`, `table3_row2_coeff`, `table3_row2_exponent`, `table3_row2_law` | `ExampleTargets.lean`, `Table3.lean` | proved |
| Table 3, row 3: `f_t'' = −t + x⁴/24 + O(x⁶)`, `m = 2`, law `(10/3)120^{1/4} E_{2,2} t^{13/4}` | `table3_row3_curvature`, `table3_row3_contact`, `table3_row3_pos`, `table3_row3_coeff`, `table3_row3_exponent`, `table3_row3_law` | `ExampleTargets.lean`, `Table3.lean` | proved |
| Composite target: `Lf_t = −et + 3eθ² + o(t+θ²)`, `m = 1`, `κ = e`, `λ = 3e`, `σ = 1`, `α = e/4` | `nest_contact`, `nest_hrem`, `sigma_nest`, `alpha_nest` | `ExampleTargets.lean`, `AngularExamples.lean` | proved |
| Composite target: formula for `Lf_t/f_t`; positive for `z < 1`, zero only at `z = 1` | `nest_L`, `nest_L_eq_bracket`, `nest_bracket_pos`, `nest_bracket_eq_zero_iff`, `nest_L0_pos`, `nest_L0_zero`, `nest_hqpos` | `ExampleTargets.lean`, `AngularExamples.lean` | proved |
| eq. (20), the three laws | `nest_law_p2`, `nest_law_p3`, `nest_law_p32`, `nest_laws`, `nest_law` (any `p > 1`) | `AngularExamples.lean` | proved |

## Section 4.5. Four angular families and two-input lifts

| Paper statement | Lean | File | Status |
|---|---|---|---|
| eq. (21), the four families | `fExp`, `fNest`, `fFour`, `fTwo` | `AngularExamples.lean`, `ExampleTargets.lean` | definition |
| "disk loss E_D(t) = E_2(t)/4, since ∫_0^1 r³dr = 1/4" | `radial_integral`, `disk_loss_polar`, `disk_loss_cartesian`, `disk_loss_supportClass`, `ED_eq` | `ValidationDeductions.lean`, `MultiContactExamples.lean` | proved |
| Contact data `(1, e, 3e/2)` of the exponential family, positivity elsewhere | `exp_L`, `exp_hrem`, `exp_hqpos` | `AngularExamples.lean` | proved |
| Contact data `(1, e, 3e)` of the nested family | `nest_hrem`, `nest_hqpos` | `AngularExamples.lean` | proved |
| Contact data `(4, 15, 8)` of the fourfold family, positivity elsewhere | `four_L`, `four_hrem`, `four_hqpos` | `AngularExamples.lean` | proved |
| Contact data `(6, 143, 531/10)` of the two-harmonic family; `q_0 = (1−cos6θ)(33/20+(13/10)cos6θ)`, six zeros, positive elsewhere | `two_L`, `two_hrem`, `two_hqpos` | `AngularExamples.lean` | proved |
| Squared-loss laws of the four families | `exp_law_ninehalf`, `nest_law_ninehalf`, `four_law`, `two_law` | `AngularExamples.lean`, `MultiContactExamples.lean` | proved |
| eq. (22), `C_D = (n/4)(80√5/567)κ^{9/2}/λ^{5/2}` | `exp_disk_law`, `nest_disk_law`, `four_disk_law`, `two_disk_law`, `disk_coeff_eq` | `MultiContactExamples.lean`, `ValidationDeductions.lean` | proved |
| eq. (22), `t_pred(ε) = (ε/C_D)^{2/9}` | `t_pred_iff`, `budget_boundary_ninehalf` | `ValidationDeductions.lean`, `TextDeductions.lean` | proved |
| Decimal values of `C_D`; Table 4; QP runs | — | — | numerical |
| Even profiles: the replacement is `A cos θ`, `A = f_t(β)/cos β` | `sineRepl_even`, `sineRepl_even_of_abs_le` | `ValidationDeductions.lean` | proved |
| "Feasibility requires positive outside stiffness and nonnegative joining jumps" | `sineRepl_mem_supportClass`, `multiRepl_mem_supportClass` | `SupportMembership.lean`, `PiecewiseSupport.lean` | proved |
| "A nonnegative periodic potential μ with Lμ = h*−f_t and ∫μ d(Lh*) = 0 proves that h* minimizes", with `∫(h*−f_t)(h−h*) = ∫μ d(Lh) ≥ 0` | `potential_witness`, `pairing_nonneg` | `PotentialWitnesses.lean` | proved (`∫_T μ d(Lh)` read as `∫_T (μ''+μ) h dθ` for a `C²` potential) |
| "The even profiles' residual balance and single sign change yield this potential" | `even_profile_potential`, `evenPotential_properties`, `even_profile_optimal`; several arcs: `multi_even_profile_optimal` | `PotentialWitnesses.lean`, `EvenProfileWitness.lean` | proved (feasibility of the replacement in `H` is a hypothesis, as in the paper) |
| Angular QP constraints `y_i ≥ 0`, `y_{i−1}+y_{i+1}−2cosΔ·y_i ≥ 0` | `supportClass_nodal_constraints`, `supportClass_second_difference` (they hold for every `h ∈ H`) | `PotentialWitnesses.lean` | proved (necessity); the converse for piecewise-sine interpolants is cited |
| Checked ranges of the reference construction; root finding and quadrature | — | — | numerical |
| Counterexample: `Lf_t = 1 − (1+t)cos2θ`; two contacts with `(κ, λ) = (1, 2)` | `cex_Lf`, `cex_contact_zero`, `cex_contact_pi`, `cex2_hrem`, `cex2_hqpos` | `RepresentationCounterexample.lean`, `AngularExamples.lean` | proved |
| Counterexample: `E_2(t) ~ (20√10/567) t^{9/2}` in the full support class | `cex2_law`, `cex_leading_constant` | `MultiContactExamples.lean`, `RepresentationCounterexample.lean` | proved |
| Counterexample: feasible iff `a ≥ 3\|b\|` | `cex_feasible_iff`, `cex_L_nonneg_iff` | `RepresentationCounterexample.lean` | proved |
| Counterexample: average loss `Q`, identity for `Q(a,b) − Q(a_*,b_*)`, nonnegativity | `cex_loss`, `cex_Q_identity`, `cex_Q_identity_nonneg`, `cex_Q_min` | `RepresentationCounterexample.lean` | proved |
| Counterexample: exact restricted loss `2πt²/19`; the exponent changes from `9/2` to `2` | `cex_isLeast`, `cex_sInf`, `EWcex_eq`, `cex_exponent_change` | `RepresentationCounterexample.lean`, `ValidationDeductions.lean`, `MultiContactExamples.lean` | proved |

## Counts

The table has 89 rows: 73 proved, 7 definitions, 1 cited, 8 numerical, 0 not formalized.

The four numbered results (Lemma 1, Theorems 1 and 2, Proposition 1) are proved in full.

Points where the formal statement makes something explicit that the paper leaves implicit:

- Lemma 1 minimizes over continuous convex `v` on `[-R, R]`.
- Theorem 1 reads the derivatives of `f_t` at the ends of `I` as one-sided.
- Theorem 2 assumes positivity and periodicity of `f_t` for `0 ≤ t < t0`; "single contact" is `q_0(θ) > 0` whenever `cos θ ≠ 1`.
- The multi-contact statements take the contacts pairwise distinct within the interval (Theorem 1) or within one period (Theorem 2).
- Real-valued infima over an empty feasible set are avoided by a nonemptiness hypothesis; the extended-real versions need none.
- The worked example is proved for any contact `(P_*, ρ_*)` of the model; that such a contact exists, with the decimals of eq. (16), is the numerical step.
- `∫_T μ d(Lh)` is read as `∫_T (μ''+μ) h dθ` for a `C²` potential `μ` (the definition of the pairing after two integrations by parts).
