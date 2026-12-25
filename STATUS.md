# Lean 4.19.0 coverage

The theorem in Section 1 is **not** proved in Lean. The table lists the steps that are. All integer comparisons use exact products. The grid denominator is 100000000.

| Claim | Status | Lean name and scope |
|---|---|---|
| Guard and opposite-strip separation, N ≥ 39 | PROVED | `Comparison.guard` for magnitudes from 3 through 18, including wraparound |
| Two strip moments | PROVED | `Comparison.moments` sums the entries of J in the trace products |
| Trace bound and equality cases | PROVED in part | `Comparison.cap` and `Comparison.saturation` for arbitrary common integer units. A zero or half the trace forces the other three equal. If the other three agree and the constraint is tight, the positive fourth is three times each. |
| Tilted polynomial signs and Q in both rows | PROVED | `Comparison.shifts` checks all the indicated Taylor coefficients after clearing positive denominators. The first two leading coefficients are 1. `Comparison.factors` gives both fractions in (4) and their strict bounds. |
| Strict sign in Section 5 | PROVED in part | `Comparison.dominates` for common-denominator D and opposing term E, assuming the three step bounds and the H-cubed bound on E |
| Four strict endpoint comparisons in Section 6 | PROVED | `Hann.lowFail`, `Hann.lowSafe`, `Hann.highFail`, `Hann.highSafe` prove existence and the sign for **every** rational cubic solving the four equations |
| Smallest safe grid gains | PROVED in part | `Hann.firstGrid`, `Hann.secondGrid` give both directions at every natural tick, conditional on monotone safety and its equivalence to the cubic test at the adjacent endpoints |
| Gaussian reduction, spectral maximization over real covariances, real roots | NOT covered | No distribution theory, differentiation, tilt, continuity or proof identifying the cubic with the tail |
| Sensitivity models of Section 8 | NOT covered | The endpoint calculation uses the shared extremal spectrum only |

## What is computed

`Hann.laplace` expands the 16 by 16 strip by the first remaining row, omitting zeros. `Hann.Jet` carries the three coefficients about 1 and the value at 3. These operations directly define the computation. There is no separate theorem about polynomial rings or general determinants. Two strips and the scaled spectrum (3,1,1,1) give the denominator. The numerator uses 8515 = 131 × 130 / 2. `Hann.sound` checks a fraction-free witness against all four equations, then applies `Hann.uniqueLead` to compare it with any other witness.

`Comparison.spike` verifies the extremal spectrum in units of 2/3. Examples after it instantiate both D chains and the shortest transform. Each endpoint supplies its own solution. `Hann.stepExample` supplies a consistent monotone predicate for either pair.

Run `sh check.sh` at the repository root. Each file imports only Std. The script checks the axiom reports and rejects lowering either safe tick or raising the first failing tick by one. No native_decide is used. Lean and shell code are MIT. This text is CC BY 4.0.
