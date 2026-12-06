# Numerical reproduction report

This report compares newly computed Rust outputs with all 134 source entries. Deterministic values are checked in arbitrary precision against the rounding cell of the printed value. Solver outcomes are reported side by side; elapsed times are measurements from this run. Missing or invalid outputs fail the run.

| ID | Final section | Quantity | Category | Printed | Rust value after scale | Result |
|---:|---|---|---|---:|---:|---|
| 0 | 4.2 | law error range (%) | deterministic | -0.105 | -1.0461962433404823e-1 | PASS |
| 1 | 4.2 | law error range (%) | deterministic | -3.345 | -3.3448535107145987e0 | PASS |
| 2 | 4.3 | 96-query median totals (ms) | timing | 0.652 | 2.6657500000000001e-1 | MEASURED |
| 3 | 4.3 | 96-query median totals (ms) | timing | 33.017 | 7.2646119999999996e0 | MEASURED |
| 4 | 4.1 | P* | deterministic | 47.3927425110 | 4.7392742511048255e1 | PASS |
| 5 | 4.1 | rho* | deterministic | 123.5145606640 | 1.2351456066396609e2 | PASS |
| 6 | 4.1 | kappa | deterministic | 0.00129863225145 | 1.2986322514466160e-3 | PASS |
| 7 | 4.1 | lambda | deterministic | 0.000155616664150 | 1.5561666414964822e-4 | PASS |
| 8 | 4.1 | K | deterministic | 1.070383747734286e-4 | 1.0703837477342860e-4 | PASS |
| 9 | 4.1 | K (pre-fit record) | deterministic | 1.070383747734286e-4 | 1.0703837477342860e-4 | PASS |
| 10 | 4.1 | K t^(9/2) | deterministic | 2.09059e-7 | 2.0905932572935273e-7 | PASS |
| 11 | 4.1 | K t^(9/2) | deterministic | 4.73047e-6 | 4.7304725405924028e-6 | PASS |
| 12 | 4.1 | K t^(9/2) | deterministic | 1.07038e-4 | 1.0703837477342860e-4 | PASS |
| 13 | 4.1 | K t^(9/2) | deterministic | 2.42200e-3 | 2.4220019407833102e-3 | PASS |
| 14 | 4.1 | K t^(9/2) | deterministic | 5.48036e-2 | 5.4803647883995443e-2 | PASS |
| 15 | 4.1 | K t^(9/2) | deterministic | 1.24006 | 1.2400649936810548e0 | PASS |
| 16 | 4.2 | E_ref | deterministic | 2.09278e-7 | 2.0927827187119716e-7 | PASS |
| 17 | 4.2 | E_ref | deterministic | 4.74039e-6 | 4.7403909996733823e-6 | PASS |
| 18 | 4.2 | E_ref | deterministic | 1.07488e-4 | 1.0748814895954416e-4 | PASS |
| 19 | 4.2 | E_ref | deterministic | 2.44244e-3 | 2.4424398345201420e-3 | PASS |
| 20 | 4.2 | E_ref | deterministic | 5.57362e-2 | 5.5736211440134381e-2 | PASS |
| 21 | 4.2 | E_ref | deterministic | 1.28298 | 1.2829787535612713e0 | PASS |
| 22 | 4.2 | law error (%) | deterministic | -0.105 | -1.0461962433404823e-1 | PASS |
| 23 | 4.2 | law error (%) | deterministic | -0.209 | -2.0923293208646618e-1 | PASS |
| 24 | 4.2 | law error (%) | deterministic | -0.418 | -4.1844072157652273e-1 | PASS |
| 25 | 4.2 | law error (%) | deterministic | -0.837 | -8.3678187065137810e-1 | PASS |
| 26 | 4.2 | law error (%) | deterministic | -1.673 | -1.6731735653410855e0 | PASS |
| 27 | 4.2 | law error (%) | deterministic | -3.345 | -3.3448535107145987e0 | PASS |
| 28 | 4.2 | QP discrepancy (%) | solver-dependent | 3.5317 | 3.5317165609259016e0 | REPORTED |
| 29 | 4.2 | QP discrepancy (%) | solver-dependent | 0.22168 | 2.2167577352496526e-1 | REPORTED |
| 30 | 4.2 | QP discrepancy (%) | solver-dependent | 0.016452 | 1.6452315292148079e-2 | REPORTED |
| 31 | 4.2 | QP discrepancy (%) | solver-dependent | 0.15507 | 1.5506717886433208e-1 | REPORTED |
| 32 | 4.2 | QP discrepancy (%) | solver-dependent | 0.010041 | 1.0041263500548681e-2 | REPORTED |
| 33 | 4.2 | QP discrepancy (%) | solver-dependent | 0.0041294 | 4.1293768777705964e-3 | REPORTED |
| 34 | 4.2 | QP discrepancy (%) | solver-dependent | 0.0069453 | 6.9453046970258114e-3 | REPORTED |
| 35 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00058571 | 5.8570646113142999e-4 | REPORTED |
| 36 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00034319 | 4.2553703880621185e-4 | REPORTED |
| 37 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00042124 | 4.2376898472529234e-4 | REPORTED |
| 38 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00011283 | 1.0272147805689968e-4 | REPORTED |
| 39 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00019983 | 1.9982901098281047e-4 | REPORTED |
| 40 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00014401 | 1.4401336330127634e-4 | REPORTED |
| 41 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00020338 | 2.0337601385200799e-4 | REPORTED |
| 42 | 4.2 | QP discrepancy (%) | solver-dependent | 0.00054463 | 5.4462949152789264e-4 | REPORTED |
| 43 | 4.2 | QP discrepancy (%) | solver-dependent | 0.0012552 | 1.2552422266720598e-3 | REPORTED |
| 44 | 4.2 | QP discrepancy (%) | solver-dependent | 0.044956 | 1.3191011132973607e-2 | REPORTED |
| 45 | 4.2 | QP discrepancy (%) | solver-dependent | 0.26355 | 2.6357295750873977e-1 | REPORTED |
| 46 | 4.2 | t=8, 8193-node discrepancy (%) | solver-dependent | 0.40733 | 4.0738012398533474e-1 | REPORTED |
| 47 | 4.2 | binary64 vs 60-digit agreement | solver-dependent | 1.16e-11 | 1.2655654302307084e-11 | REPORTED |
| 48 | 4.1 | budget 65(0.01)^2 | deterministic | 0.0065 | 6.4999999999999997e-3 | PASS |
| 49 | 4.1 | t_pred, rho_pred | deterministic | 2.4906075488 | 2.4906075488010524e0 | PASS |
| 50 | 4.1 | t_pred, rho_pred | deterministic | 121.0239531152 | 1.2102395311516504e2 | PASS |
| 51 | 4.2 | reference RMSE at t_pred | deterministic | 0.0100525101 | 1.0052510089530323e-2 | PASS |
| 52 | 4.3 | medians (ms) | timing | 0.558 | 8.0549999999999997e-3 | MEASURED |
| 53 | 4.3 | medians (ms) | timing | 0.037 | 3.0759000000000002e-2 | MEASURED |
| 54 | 4.3 | medians (ms) | timing | 0.582 | 4.0307000000000003e-2 | MEASURED |
| 55 | 4.3 | medians (ms) | timing | 1.476 | 9.1162999999999994e-2 | MEASURED |
| 56 | 4.3 | medians (ms) | timing | 2.346 | 3.6308800000000002e-1 | MEASURED |
| 57 | 4.3 | medians (ms) | timing | 3.891 | 5.9346399999999999e-1 | MEASURED |
| 58 | 4.3 | medians (ms) | timing | 8.253 | 6.9308090000000000e0 | MEASURED |
| 59 | 4.3 | medians (ms) | timing | 341.249 | 6.4071847000000002e2 | MEASURED |
| 60 | 4.3 | medians (ms) | timing | 350.484 | 6.4698239599999999e2 | MEASURED |
| 61 | 4.3 | medians (ms) | timing | 0.465 | 8.0859999999999994e-3 | MEASURED |
| 62 | 4.3 | medians (ms) | timing | 0.044 | 7.6153999999999999e-2 | MEASURED |
| 63 | 4.3 | medians (ms) | timing | 0.513 | 8.4239999999999995e-2 | MEASURED |
| 64 | 4.3 | medians (ms) | timing | 1.187 | 3.6373899999999998e-1 | MEASURED |
| 65 | 4.3 | medians (ms) | timing | 7.911 | 1.4607969999999999e0 | MEASURED |
| 66 | 4.3 | medians (ms) | timing | 9.070 | 1.8245359999999999e0 | MEASURED |
| 67 | 4.3 | medians (ms) | timing | 8.599 | 8.2373449999999995e0 | MEASURED |
| 68 | 4.3 | medians (ms) | timing | 1342.498 | 2.5897513090000002e3 | MEASURED |
| 69 | 4.3 | medians (ms) | timing | 1351.703 | 2.5981407620000000e3 | MEASURED |
| 70 | 4.3 | medians (ms) | timing | 0.520 | 7.4339999999999996e-3 | MEASURED |
| 71 | 4.3 | medians (ms) | timing | 0.181 | 2.5914100000000001e-1 | MEASURED |
| 72 | 4.3 | medians (ms) | timing | 0.652 | 2.6657500000000001e-1 | MEASURED |
| 73 | 4.3 | medians (ms) | timing | 1.342 | 4.5764700000000003e-1 | MEASURED |
| 74 | 4.3 | medians (ms) | timing | 31.830 | 6.0548700000000002e0 | MEASURED |
| 75 | 4.3 | medians (ms) | timing | 33.017 | 7.2646119999999996e0 | MEASURED |
| 76 | 4.3 | medians (ms) | timing | 7.445 | 7.0831590000000002e0 | MEASURED |
| 77 | 4.3 | medians (ms) | timing | 5106.117 | 8.8009255740000008e3 | MEASURED |
| 78 | 4.3 | medians (ms) | timing | 5114.609 | 8.8078237019999997e3 | MEASURED |
| 79 | 4.3 | 96-query total ranges (ms) | timing | 0.432 | 1.6138600000000000e-1 | MEASURED |
| 80 | 4.3 | 96-query total ranges (ms) | timing | 1.009 | 3.3889200000000003e-1 | MEASURED |
| 81 | 4.3 | 96-query total ranges (ms) | timing | 31.668 | 5.8613540000000004e0 | MEASURED |
| 82 | 4.3 | 96-query total ranges (ms) | timing | 34.289 | 7.5016509999999998e0 | MEASURED |
| 83 | 4.3 | 96-query total ranges (ms) | timing | 5034.882 | 7.9735541350000003e3 | MEASURED |
| 84 | 4.3 | 96-query total ranges (ms) | timing | 5226.300 | 9.5607120099999993e3 | MEASURED |
| 85 | 4.3 | QP status counts | solver-dependent | 378 | 3.7800000000000000e2 | REPORTED |
| 86 | 4.3 | QP status counts | solver-dependent | 177 | 1.7700000000000000e2 | REPORTED |
| 87 | 4.3 | QP status counts | solver-dependent | 201 | 2.0100000000000000e2 | REPORTED |
| 88 | 4.3 | borderline query | deterministic | 2.48938518 | 2.4893851789280466e0 | PASS |
| 89 | 4.3 | borderline query | deterministic | 0.00648566 | 6.4856566633772969e-3 | PASS |
| 90 | 4.3 | borderline query | deterministic | 0.00655391 | 6.5539141157521944e-3 | PASS |
| 91 | 4.3 | settings, SLSQP calls | deterministic | 108 | 1.0800000000000000e2 | PASS |
| 92 | 4.3 | settings, SLSQP calls | deterministic | 3852 | 3.8520000000000000e3 | PASS |
| 93 | 4.3 | P1 (MW) | solver-dependent | 75 | 7.4999999999999929e1 | REPORTED |
| 94 | 4.3 | widest correction interval (MW) | deterministic | 28.925 | 2.8925174215347806e1 | PASS |
| 95 | 4.3 | widest correction interval (MW) | deterministic | 65.860 | 6.5860367210144403e1 | PASS |
| 96 | 4.3 | max paired objective change | solver-dependent | 3.85e-8 | 3.8520738598890603e-8 | REPORTED |
| 97 | 4.3 | max coordinate change | solver-dependent | 7.70e-4 | 7.6982959244809024e-4 | REPORTED |
| 98 | 4.4 | loss exponents 17/6, 13/4, 9/2 | deterministic | 2.8333333333 | 2.8333333333333335e0 | PASS |
| 99 | 4.4 | loss exponents 17/6, 13/4, 9/2 | deterministic | 3.25 | 3.2500000000000000e0 | PASS |
| 100 | 4.4 | loss exponents 17/6, 13/4, 9/2 | deterministic | 4.5 | 4.5000000000000000e0 | PASS |
| 101 | 4.4 | kappa = e, lambda = 3e | deterministic | 2.718281828 | 2.7182818284590451e0 | PASS |
| 102 | 4.4 | kappa = e, lambda = 3e | deterministic | 8.154845485 | 8.1548454853771357e0 | PASS |
| 103 | 4.5 | C_D | deterministic | 0.211491 | 2.1149142094482679e-1 | PASS |
| 104 | 4.5 | C_D | deterministic | 0.0373868 | 3.7386754478216412e-2 | PASS |
| 105 | 4.5 | C_D | deterministic | 341.726 | 3.4172568956238536e2 | PASS |
| 106 | 4.5 | C_D | deterministic | 115175 | 1.1517522125335428e5 | PASS |
| 107 | 4.5 | parameter error (%) | deterministic | -0.963 | -9.6334878977264704e-1 | PASS |
| 108 | 4.5 | parameter error (%) | deterministic | -0.356 | -3.5567260156813940e-1 | PASS |
| 109 | 4.5 | parameter error (%) | deterministic | -0.129 | -1.2903224946361994e-1 | PASS |
| 110 | 4.5 | parameter error (%) | deterministic | 0.332 | 3.3155072488963033e-1 | PASS |
| 111 | 4.5 | parameter error (%) | deterministic | 0.100 | 1.0015300901223674e-1 | PASS |
| 112 | 4.5 | parameter error (%) | deterministic | 0.033 | 3.3419830970565861e-2 | PASS |
| 113 | 4.5 | parameter error (%) | deterministic | -7.385 | -7.3853059049959580e0 | PASS |
| 114 | 4.5 | parameter error (%) | deterministic | -2.725 | -2.7247357120294500e0 | PASS |
| 115 | 4.5 | parameter error (%) | deterministic | -0.988 | -9.8847458479232098e-1 | PASS |
| 116 | 4.5 | parameter error (%) | deterministic | -25.191 | -2.5191334844141533e1 | PASS |
| 117 | 4.5 | parameter error (%) | deterministic | -10.030 | -1.0029979061526417e1 | PASS |
| 118 | 4.5 | parameter error (%) | deterministic | -3.740 | -3.7398308254553196e0 | PASS |
| 119 | 4.5 | QP loss / budget (%) | solver-dependent | 98.415 | 9.8415177375813798e1 | REPORTED |
| 120 | 4.5 | QP loss / budget (%) | solver-dependent | 100.453 | 1.0045251533307996e2 | REPORTED |
| 121 | 4.5 | QP loss / budget (%) | solver-dependent | 88.602 | 8.8601920970698870e1 | REPORTED |
| 122 | 4.5 | QP loss / budget (%) | solver-dependent | 64.903 | 6.4902653706571314e1 | REPORTED |
| 123 | 4.5 | contact data (n, kappa, lambda) | deterministic | 15 | 1.5000000000000000e1 | PASS |
| 124 | 4.5 | contact data (n, kappa, lambda) | deterministic | 8 | 8.0000000000000000e0 | PASS |
| 125 | 4.5 | contact data (n, kappa, lambda) | deterministic | 143 | 1.4300000000000000e2 | PASS |
| 126 | 4.5 | contact data (n, kappa, lambda) | deterministic | 53.1 | 5.3100000000000001e1 | PASS |
| 127 | 4.5 | checked ranges of t | deterministic | 0.1 | 1.0000000000000001e-1 | PASS |
| 128 | 4.5 | checked ranges of t | deterministic | 0.02 | 2.0000000000000000e-2 | PASS |
| 129 | 4.5 | checked ranges of t | deterministic | 0.0048 | 4.7999999999999996e-3 | PASS |
| 130 | 4.5 | 2048-to-4096 change, corrected-loss difference | solver-dependent | 7.4e-5 | 7.3765750697063481e-5 | REPORTED |
| 131 | 4.5 | 2048-to-4096 change, corrected-loss difference | solver-dependent | 7.7e-6 | 7.6800450672376286e-6 | REPORTED |
| 132 | 4.2 | 39 interior dual-potential samples (loop j = 1..39) | deterministic | 39 | 3.9000000000000000e1 | PASS |
| 133 | 4.5 | exact loss 2*pi*t^2/19 in the span {1, cos 2theta} | deterministic | true | true | PASS |

## Output integrity and camera-ready additions

- Read 298 JSON artifacts and their CSV companions; detailed trial, dispatch, QP node, and Figure 1 inventories: **PASS**.
- timing trials: expected 27, observed Some(27): **PASS**.
- timed query records: expected 1134, observed Some(1134): **PASS**.
- 96-query prediction agreement: expected 95, observed Some(95): **PASS**.
- 96-query selective fit count: expected 1, observed Some(1): **PASS**.
- selective classification agreement: expected 96, observed Some(96): **PASS**.
- All 27 timing groups, 1134 unique query records, 378 patch successes, and 378 corrected QP feasibility checks: **PASS**.
- All three actual interval targets and their complete Table 3 laws: **PASS**.

## QP statuses and feasibility

| Item | t | Nodes | Source status | Rust status | Post-lift feasible |
|---|---:|---:|---|---|---|
| refinement | 0.25 | 1025 | "Solved" | "Solved" | true |
| refinement | 0.5 | 1025 | "Solved" | "Solved" | true |
| refinement | 1.0 | 1025 | "Solved" | "Solved" | true |
| refinement | 2.0 | 1025 | "Solved" | "AlmostSolved" | true |
| refinement | 4.0 | 1025 | "AlmostSolved" | "AlmostSolved" | true |
| refinement | 8.0 | 1025 | "AlmostSolved" | "AlmostSolved" | true |
| refinement | 0.25 | 2049 | "Solved" | "Solved" | true |
| refinement | 0.5 | 2049 | "Solved" | "Solved" | true |
| refinement | 1.0 | 2049 | "Solved" | "Solved" | true |
| refinement | 2.0 | 2049 | "AlmostSolved" | "Solved" | true |
| refinement | 4.0 | 2049 | "AlmostSolved" | "AlmostSolved" | true |
| refinement | 8.0 | 2049 | "AlmostSolved" | "AlmostSolved" | true |
| refinement | 0.25 | 4097 | "Solved" | "Solved" | true |
| refinement | 0.5 | 4097 | "Solved" | "Solved" | true |
| refinement | 1.0 | 4097 | "Solved" | "AlmostSolved" | true |
| refinement | 2.0 | 4097 | "AlmostSolved" | "AlmostSolved" | true |
| refinement | 4.0 | 4097 | "AlmostSolved" | "AlmostSolved" | true |
| refinement | 8.0 | 4097 | "AlmostSolved" | "AlmostSolved" | true |
| refinement-followup | 8.0 | 8193 | "AlmostSolved" | "AlmostSolved" | true |

## Angular QP statuses

| Family | t | Nodes | Source status | Rust status | Accepted current iterate |
|---|---:|---:|---|---|---|
| "cosine" | 0.1 | 256 | "Solved" | "Solved" | true |
| "cosine" | 0.1 | 512 | "Solved" | "Solved" | true |
| "cosine" | 0.1 | 1024 | "Solved" | "Solved" | true |
| "cosine" | 0.1 | 2048 | "Solved" | "Solved" | true |
| "cosine" | 0.1 | 4096 | "Solved" | "Solved" | true |
| "cosine" | 0.1 | 8192 | "Solved" | "AlmostSolved" | true |
| "cosine" | 0.05 | 256 | "Solved" | "Solved" | true |
| "cosine" | 0.05 | 512 | "Solved" | "Solved" | true |
| "cosine" | 0.05 | 1024 | "Solved" | "Solved" | true |
| "cosine" | 0.05 | 2048 | "Solved" | "Solved" | true |
| "cosine" | 0.05 | 4096 | "Solved" | "Solved" | true |
| "cosine" | 0.05 | 8192 | "Solved" | "Solved" | true |
| "cosine" | 0.02 | 256 | "Solved" | "Solved" | true |
| "cosine" | 0.02 | 512 | "Solved" | "Solved" | true |
| "cosine" | 0.02 | 1024 | "Solved" | "Solved" | true |
| "cosine" | 0.02 | 2048 | "Solved" | "Solved" | true |
| "cosine" | 0.02 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.02 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.01 | 256 | "Solved" | "Solved" | true |
| "cosine" | 0.01 | 512 | "Solved" | "Solved" | true |
| "cosine" | 0.01 | 1024 | "Solved" | "Solved" | true |
| "cosine" | 0.01 | 2048 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.01 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.01 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.02355901699871758 | 512 | "Solved" | "Solved" | true |
| "cosine" | 0.02355901699871758 | 1024 | "Solved" | "Solved" | true |
| "cosine" | 0.02355901699871758 | 2048 | "Solved" | "Solved" | true |
| "cosine" | 0.02355901699871758 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.005 | 256 | "Solved" | "Solved" | true |
| "cosine" | 0.005 | 512 | "Solved" | "Solved" | true |
| "cosine" | 0.005 | 1024 | "Solved" | "Solved" | true |
| "cosine" | 0.005 | 2048 | "Solved" | "Solved" | true |
| "cosine" | 0.002 | 256 | "Solved" | "Solved" | true |
| "cosine" | 0.002 | 512 | "DualInfeasible" | "DualInfeasible" | false |
| "cosine" | 0.002 | 1024 | "DualInfeasible" | "DualInfeasible" | false |
| "cosine" | 0.002 | 2048 | "AlmostSolved" | "AlmostSolved" | true |
| "cosine" | 0.001 | 256 | "DualInfeasible" | "DualInfeasible" | false |
| "cosine" | 0.001 | 512 | "DualInfeasible" | "DualInfeasible" | false |
| "cosine" | 0.001 | 1024 | "DualInfeasible" | "DualInfeasible" | false |
| "cosine" | 0.001 | 2048 | "DualInfeasible" | "DualInfeasible" | false |
| "nested" | 0.0692509997742448 | 2048 | "Solved" | "Solved" | true |
| "nested" | 0.0692509997742448 | 4096 | "Solved" | "Solved" | true |
| "nested" | 0.0346254998871224 | 2048 | "Solved" | "Solved" | true |
| "nested" | 0.0346254998871224 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "nested" | 0.0173127499435612 | 2048 | "Solved" | "Solved" | true |
| "nested" | 0.0173127499435612 | 4096 | "Solved" | "Solved" | true |
| "nested" | 0.0173127499435612 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "nested" | 0.0086563749717806 | 2048 | "Solved" | "Solved" | true |
| "nested" | 0.0086563749717806 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "nested" | 0.0086563749717806 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "fourfold" | 0.009124577093334 | 2048 | "Solved" | "Solved" | true |
| "fourfold" | 0.009124577093334 | 4096 | "Solved" | "Solved" | true |
| "fourfold" | 0.004562288546667 | 2048 | "Solved" | "Solved" | true |
| "fourfold" | 0.004562288546667 | 4096 | "Solved" | "Solved" | true |
| "fourfold" | 0.0022811442733335 | 2048 | "Solved" | "Solved" | true |
| "fourfold" | 0.0022811442733335 | 4096 | "Solved" | "Solved" | true |
| "fourfold" | 0.0022811442733335 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "fourfold" | 0.00114057213666675 | 2048 | "AlmostSolved" | "AlmostSolved" | true |
| "fourfold" | 0.00114057213666675 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "fourfold" | 0.00114057213666675 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "twoharmonic" | 0.00250325885536813 | 2048 | "AlmostSolved" | "AlmostSolved" | true |
| "twoharmonic" | 0.00250325885536813 | 4096 | "Solved" | "Solved" | true |
| "twoharmonic" | 0.00125162942768407 | 2048 | "Solved" | "Solved" | true |
| "twoharmonic" | 0.00125162942768407 | 4096 | "Solved" | "Solved" | true |
| "twoharmonic" | 0.000625814713842033 | 2048 | "Solved" | "Solved" | true |
| "twoharmonic" | 0.000625814713842033 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "twoharmonic" | 0.000625814713842033 | 8192 | "AlmostSolved" | "AlmostSolved" | true |
| "twoharmonic" | 0.000312907356921017 | 2048 | "Solved" | "Solved" | true |
| "twoharmonic" | 0.000312907356921017 | 4096 | "AlmostSolved" | "AlmostSolved" | true |
| "twoharmonic" | 0.000312907356921017 | 8192 | "AlmostSolved" | "AlmostSolved" | true |

Dispatch incumbent unit-1 range: `74.99999999999993` to `75.0` MW. Maximum paired original-objective change: `3.85207385988906e-8`; maximum paired coordinate change: `0.0007698295924480902`. These are the current solver's computed values.

134 source checks processed; **0 failed checks including output-integrity checks**. Rust outputs are never replaced by saved source results.
