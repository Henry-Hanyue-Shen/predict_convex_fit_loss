Kraft sequential least-squares programming (SLSQP) solver vendored from
[`slsqp-rssl` 0.1.0](https://github.com/shuoli84/slsqp-rssl/tree/4091ed1215556e6d7ccc334c17a3f6333f52c547),
commit `4091ed1215556e6d7ccc334c17a3f6333f52c547`, under the
Massachusetts Institute of Technology (MIT) license.

The original MIT license is retained in `LICENSE`.
This Rust translation uses Dieter Kraft's algorithm, the Broyden–Fletcher–Goldfarb–Shanno
(BFGS) Hessian update, L1 merit line search, constrained least-squares subproblems,
Lawson–Hanson nonnegative least squares (NNLS), and Householder transformations.

Local changes

- Place imports under `dispatch::kraft` and remove unused WebAssembly bindings.
- Add analytic gradient and Jacobian callbacks and evaluation counts. Dispatch
  supplies callbacks; tests and standalone interfaces retain finite differences.
- Copy and scatter the reflector row in the least-squares with equality and
  inequality constraints (LSEI) Householder step to keep mutable storage disjoint.
- Restore Kraft's zero-curvature BFGS reset, reset counting, convergence guard
  for inconsistent linearization, and finite-value guard.
- Clamp least-squares (LSQ) steps and line-search points to bounds; all dispatch
  variables have finite bounds.
- Preserve Givens-radius and NNLS-diagonal signs and the last-index step-length tie rule.

We checked the restored conditions and LSQ/NNLS control flow against
[SciPy's Kraft source](https://github.com/scipy/scipy/blob/v1.15.0/scipy/optimize/slsqp/slsqp_optmz.f).

The retained upstream tests and added analytic equality/active-inequality test pass.
[Dispatch results](../../../../../notes/dispatch.md) and
[COMPARISON.md](../../../../../COMPARISON.md) report agreement with the SciPy records.
