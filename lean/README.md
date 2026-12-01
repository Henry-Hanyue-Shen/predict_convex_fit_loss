# Lean formalization: Predicting Convex-Fitting Loss Near Critical Multiobjective Preferences

**Paper.** Henry H. Shen and Pavel B. Dubovski, *Predicting Convex-Fitting Loss Near Critical
Multiobjective Preferences*, EMO 2027 (Evolutionary Multi-Criterion Optimization), Springer LNCS.

The paper predicts the minimum loss of fitting a convex function to a target that has just crossed
the boundary of convexity. Near an isolated interior curvature contact of order `2m`, the minimum
integrated squared loss is asymptotic to `α²σE_{m,2} t^{2+5/(2m)}`, where `t` is the displacement
past the convexity threshold and the coefficient is computed from local derivatives; for quadratic
contact this is the `t^{9/2}` law. The law extends to support functions and loss powers `p > 1`, and
transfers to prescribed representations under a feasible approximation condition. This folder
contains a Lean 4 formalization of these results on top of Mathlib.

All theorems and deductions of the paper are formalized here with the assistance of large language models.

"Deductions" are the mathematical claims derived in the text: instantiations, scaling arguments and
remarks that state a consequence. Numerical computations are not deductions and are not formalized;
see [What is not formalized](#what-is-not-formalized). The complete audit, statement by statement,
is in [`CLAIM_MAP.md`](CLAIM_MAP.md).

## Build

Versions: Lean `v4.30.0` (pinned in `lean-toolchain`), Mathlib `v4.30.0` (pinned in `lakefile.toml`
and `lake-manifest.json`).

1. Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager. It reads
   `lean-toolchain` and installs the right Lean version.
2. From this folder run

   ```
   lake exe cache get
   lake build
   ```

   `lake exe cache get` downloads the prebuilt Mathlib; `lake build` then compiles the 30 modules of
   this library (a few minutes). The build must end with `Build completed successfully` and no
   errors.

## Axiom check

Every module ends with `#print axioms` commands for its main results, so the axiom report is part
of the build output. To reproduce `axioms_output.txt`:

```
lake build 2>&1 | grep "depends on axioms"
```

(after a completed build, `lake build` replays the stored messages). Expected: 276 lines, each ending in

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean's classical logic. No `sorry`, no `admit` and no
additional axiom occurs in the sources:

```
grep -rnE "sorry|admit|^axiom" PredictConvexFitLoss PredictConvexFitLoss.lean
```

returns nothing.

## Paper statements and their Lean names

All names are in namespace `PredictConvexFitLoss`; files are in `PredictConvexFitLoss/`.
`~` means that the ratio tends to 1 as `t → 0+`.

| Paper (final numbering) | Lean | File |
|---|---|---|
| Lemma 1 (normalized problem, eqs. (7)–(8)) | `lemma1`, `balance_existsUnique`, `lemma1_minimizer`; uniqueness of the minimizer: `lemma1_unique` | `Lemma1.lean`, `TextDeductions.lean` |
| eq. (6), `g_t → ψ_m` in `C²_loc` | `normalized_tendsto_C2` | `TextDeductions.lean` |
| Theorem 1, eq. (9) | `theorem1` | `Theorem1.lean` |
| Theorem 1, eq. (10) (`t^{9/2}` law) | `theorem1_ninehalf` | `Theorem1.lean` |
| Theorem 1, chord construction | `theorem1_chord` | `Theorem1.lean` |
| Closed forms `b_{m,2}`, `E_{1,2}`, coefficient of (10) | `b2_balance`, `modelLoss_one_two`, `coeff_ninehalf` | `ClosedForms.lean` |
| Remark after Theorem 1 (several contacts: coefficients add) | `theorem1_multi` | `Theorem1MultiContact.lean` |
| Theorem 2, eq. (12) | `theorem2` | `Theorem2.lean` |
| Remark after Theorem 2 (`E_p(t) = Σ_j C_j t^{ν_j} + o(Σ_j t^{ν_j})`) | `theorem2_multi` | `Theorem2MultiContact.lean` |
| Piecewise-smooth functions with `h''+h ≥ 0` and upward jumps are support functions | `mem_supportClass_of_PW`, `multiRepl_mem_supportClass` | `PiecewiseSupport.lean` |
| Proposition 1, eq. (13) | `transfer` | `Proposition1.lean` |
| Grid schedule `Δ = o(t^{9/8})` (Section 3.2) | `grid_transfer`, `interp_error_bound`, `schedule_arith` | `GridSchedule.lean` |
| Basis change, span monotonicity, fixed-input coefficient form | `basis_change`, `span_mono_ennreal`, `cone_forall_iff_convexOn`, `pl_convex_iff` | `Representations.lean` |
| Section 4.1, curvature (15), uniqueness of the contact, law (18) | `chp_curvature`, `chp_contact_unique`, `chp_prediction_law` | `CostEmissionExample.lean`, `ValidationDeductions.lean` |
| Sections 4.2 and 4.5, optimality witnesses by a nonnegative potential | `interval_potential_witness`, `potential_witness`, `even_profile_optimal` | `PotentialWitnesses.lean`, `EvenProfileWitness.lean` |
| Section 4.3, loss interval under a relative error bound | `loss_interval_of_relErr` | `ValidationDeductions.lean` |
| Table 3 | `table3_row1_law`, `table3_row2_law`, `table3_row3_law` | `Table3.lean` |
| eq. (20), composite target | `nest_laws` (`nest_law_p2`, `nest_law_p3`, `nest_law_p32`) | `AngularExamples.lean` |
| eq. (21), four families: contact data and laws | `exp_law_ninehalf`, `nest_law_ninehalf`, `four_law`, `two_law` | `AngularExamples.lean`, `MultiContactExamples.lean` |
| eq. (22), disk coefficient `C_D`, `E_D = E_2/4` | `disk_loss_cartesian`, `exp_disk_law`, `nest_disk_law`, `four_disk_law`, `two_disk_law` | `ValidationDeductions.lean`, `MultiContactExamples.lean` |
| Representation counterexample (Section 4.5) | `cex_feasible_iff`, `cex_isLeast`, `cex2_law`, `cex_exponent_change` | `RepresentationCounterexample.lean`, `MultiContactExamples.lean` |

## Modules

| File | Content |
|---|---|
| `Lemma1.lean` | Section 2.1: `ψ_m`, balance equation, Lemma 1 |
| `ClosedForms.lean` | scales of eq. (5), closed forms for squared loss |
| `Theorem1Lemmas.lean`, `Theorem1.lean` | Theorem 1 |
| `Theorem1MultiContact.lean` | several interval contacts |
| `SupportFunctions.lean`, `WindowControl.lean`, `Theorem2Lemmas.lean`, `Theorem2Bounds.lean`, `SupportMembership.lean`, `Theorem2Feasibility.lean`, `Theorem2.lean` | Theorem 2 |
| `MultiPatch.lean`, `PiecewiseSupport.lean`, `Theorem2MultiContactBounds.lean`, `Theorem2MultiContact.lean` | several angular contacts |
| `Proposition1.lean`, `Representations.lean`, `GridSchedule.lean` | Section 3.2 |
| `RepresentationCounterexample.lean` | counterexample of Section 4.5 |
| `CostEmissionExample.lean`, `ValidationDeductions.lean` | Sections 4.1, 4.3 and parts of 4.5 |
| `PotentialWitnesses.lean`, `EvenProfileWitness.lean` | optimality witnesses of Sections 4.2 and 4.5 |
| `ExampleTargets.lean`, `Table3.lean`, `AngularExamples.lean`, `MultiContactExamples.lean` | Sections 4.4 and 4.5 |
| `TextDeductions.lean` | deductions stated in the running text of Sections 2 and 3 |
| `RationalIdentities.lean` | auxiliary rational identities |

## What is not formalized

Numerical computations only:

- the decimal values of `P_*`, `ρ_*`, `κ`, `λ`, `K` in eqs. (16)–(18), and of `C_D`, `t_pred`, `ρ_pred`;
  in particular the existence of the contact of the worked example rests on the numerical solution
  (16), so the worked-example results are proved for any contact `(P_*, ρ_*)` of the model;
- reference fits, quadratic-program runs, solver statuses and checked parameter ranges;
- timings and the fitted numbers of Tables 1, 2 and 4; the figure.

Two results that the paper cites from the literature are not re-proved in general: the
characterization of support functions by `h ≥ 0` and `h''+h ≥ 0` as a measure, and the sufficiency of
the nodal constraints for piecewise-sine interpolants. The cases the paper uses are proved
(`mem_supportClass_of_PW`, `supportClass_L_nonneg_of_smooth`, `supportClass_nodal_constraints`).
