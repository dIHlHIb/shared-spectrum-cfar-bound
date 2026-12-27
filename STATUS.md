# Lean 4.19.0 coverage

The theorem in Section 1 is **not** proved in Lean. Missing are the Gaussian reduction, the spectral optimum over real covariances, monotonicity in the gain and the identification of the false-alarm probability with the interpolation formula. The table lists the steps that are proved. All integer comparisons use exact products. The grid denominator is 100000000.

| Claim | Status | Lean name and scope |
|---|---|---|
| Guard and opposite-strip separation, N ≥ 39 | PROVED | `Comparison.guard` for magnitudes from 3 through 18, including wraparound |
| Two strip moments | PROVED | `Comparison.moments` sums the entries of J in the trace products |
| Trace bound and equality cases | PROVED in part | `Comparison.cap` and `Comparison.saturation` for arbitrary common integer units. A zero or half the trace forces the other three equal. If the other three agree and the constraint is tight, the positive fourth is three times each. |
| Real trace bound, zero and top equality cases, and the saturation step in Section 5 | PROVED | `Hann.Spectrum.Box.cap`, `Box.faces`, `Sorted.rigid` on the trace-four real domain |
| Feasible two- and three-weight perturbations of Section 5, including a zero mode and a tied maximum | PROVED | `Hann.Spectrum.pair`, `rotate`, `triple`, `onlyStar`, `gainOrder`. The changed pair or triple need not keep its order relative to untouched entries. |
| Section 4, inequality (2) for the sum of tilted means and the monotonicity of η | PROVED | `Hann.Spectrum.etaBound`, `etaMono`, `tiltMean`. Applies to arbitrary nonnegative real strip weights of sum one. The probabilistic identification is open. |
| Tilted polynomial signs and Q in both rows | PROVED | `Comparison.shifts` checks all the indicated Taylor coefficients after clearing positive denominators. The first two leading coefficients are 1. `Comparison.factors` gives both fractions in (4) and their strict bounds. |
| Strict sign in Section 5 | PROVED in part | `Comparison.dominates` for common-denominator D and opposing term E, assuming the three step bounds and the H-cubed bound on E |
| §6 simple fractions and algebraic averaging | PROVED | `Hann.Below.unique`, `Hann.Poly.fractions`, `Hann.Poly.averaging` prove the cleared product identity and the reduction from supplied transform values to the leading coefficient for any nonempty list of distinct integer nodes. |
| §6 distinct integer nodes, arbitrary nonempty length | PROVED | `Hann.Poly.distinctFormula` constructs integer weights and a positive common denominator. `atNode`, `leadingBlend`, `factorRoots` and `distinctInterpolation` prove interpolation, the leading sum, degree bound and polynomial congruence. |
| §6 multiplicity at 1,1,1,3 | PROVED | `Hann.Poly.divide`, `shift`, `divisible`, `matchesIff` give both directions between the four jet equations and an integer polynomial quotient for the cleared residual. |
| §6 existence and unique leading ratio | PROVED | `Hann.Poly.solveMatches`, `interpolate` for any integer denominator polynomial positive at 1 and 3 and any integer numerator. |
| §6 strip determinant and numerator at q = 10⁸ | PROVED | `Hann.Poly.laplaceJet`, `stripJet`, `denominatorJet`, `numeratorJet`, `reduction` for all natural p. The reference determinant is defined by full first-row expansion. |
| §6 cubic coefficient and four endpoint signs | PROVED | `Hann.Poly.coefficient`, `cutoffs`, `gridReduction` relate the strict comparisons to the X³ coefficient in the polynomial test. |
| Four strict endpoint comparisons in Section 6 | PROVED | `Hann.lowFail`, `Hann.lowSafe`, `Hann.highFail`, `Hann.highSafe` prove existence and the sign for **every** rational cubic solving the four equations |
| Smallest safe grid gains | PROVED in part | `Hann.firstGrid`, `Hann.secondGrid` give both directions at every natural tick, conditional on monotone safety and its equivalence to the cubic test at the adjacent endpoints |
| Gaussian reduction, probability maximization over real covariances, real gain cutoffs | NOT covered | No distribution theory, differentiation, change of probability measure, continuity or proof identifying the cubic with the tail |
| Sensitivity models of Section 8 | NOT covered | The endpoint calculation uses the shared extremal spectrum only |

## Real spectra and perturbations

The unchanged paper gives the analytic argument in Sections 4 and 5. Lean now covers the deterministic mean inequality, the real cap, the feasible changes, the cubic root locations for those changes and the final saturation calculation. The [proof guide](lean/README.md) gives the formulas and examples. The proof uses real numbers constructed as classes of rational Cauchy sequences.

For real a ≤ b ≤ c ≤ m, `Sorted` requires nonnegativity, sum four and 3(a²+b²+c²+m²) ≤ 16. In [Geometry.lean](lean/Geometry.lean), `onlyStar` proves an equivalence for **every** positive tolerance. The absence of both feasible moves of that size is equivalent to a = b = c = 2/3 and m = 2. At slack, `pair` lowers a and raises m by the same amount. For a < c, `triple` leaves b unchanged, raises a and m, lowers c, preserves the first two elementary symmetric functions of the three moved weights and raises their product. The new roots are distinct and positive. The middle one exceeds 2/3 and the smallest is below 1. The polynomial changes by subtracting the product increment at every argument. `gainOrder` compares the product increments for two moves. `spike`, `equalExample` and `singularExample` cover all three branches.

[Tilt.lean](lean/Tilt.lean) expands the weighted inequality using nonnegative squares. For the list of normalized reference weights h, s₂ is the sum of their squares. With 0 ≤ v ≤ ut and u,z ≥ 0, `tiltMean` proves

```
4v / (1 + (4/3)v s₂) ≤ uz + Σᵢⱼ ut λᵢ hⱼ / (1 + ut λᵢ hⱼ).
```

Here λ ranges over the four admissible real eigenvalues. The list may contain zeros. `exampleMean` uses the rank-three receiver spectrum and a list with one zero weight. The result does not use a probability space or assume a sign on a derivative.

## What is computed

`Hann.laplace` expands the 16 by 16 strip by the first remaining row, omitting zeros. `Hann.Jet` carries the three coefficients about 1 and the value at 3. These operations directly define the computation. The polynomial proof verifies that omitting these terms preserves the residues of the full expansion. Two strips and the scaled spectrum (3,1,1,1) give the denominator. The numerator uses 8515 = 131 × 130 / 2. `Hann.sound` checks a fraction-free witness against all four equations, then applies `Hann.uniqueLead` to compare it with any other witness.

`Comparison.spike` verifies the extremal spectrum in units of 2/3. Examples after it instantiate both D chains and the shortest transform. Each endpoint supplies its own solution. `Hann.stepExample` supplies a consistent monotone predicate for either pair.

## Reading the new statements

Names in this section are in `Hann.Poly`. Polynomials are expressions built from integer constants, X, sums, negation and products. Divisibility requires a single polynomial quotient and equality at **all** integer arguments. `divide` proves the synthetic division identity at every integer node. `coeff` reads coefficients by repeated division by X. The repeated-node proof derives the first three coefficients by successive divisions by X−1 and then divides by X−3. Conversely a polynomial vanishing everywhere has zero residues, including at the repeated node.

For distinct nodes l, write P for the product of X−a. At a node a, `slope` is the product of differences with the other nodes. Given numerator n and denominator d positive at the nodes, the weights divided by the common scale equal n(a)/(d(a)P′(a)). The constructed polynomial is the sum of the scaled weights times P/(X−a). `exampleNodes` checks nodes 1 and 3. The distinct-node result takes integer coordinates, with no restriction on their number.

For `averaging`, the numerator has the special form X^(k−1)e(X). The simple fractions are cleared against the product of t+s·a for all nodes a, with s any nonzero integer and t any integer. At t=1 these are the test transform's linear factors. Homogeneity allows nonzero rational arguments by scaling. At each node the survival weight times e(a)/d(a) is the interpolation weight, with the same common denominator. The theorem identifies the resulting sum with the leading coefficient. This takes the transform values as inputs. It does not invert a Laplace transform or exchange an integral with a sum.

For the scaled extremum, `D` uses one squared strip at 3p and three at p. `N` is B¹²⁸ X¹³¹. `Remainder` uses d times the translated cubic numerator minus n times its positive denominator. `examplePolynomial` checks X³ over 1. Every endpoint theorem provides a solution and constrains all solutions.

The measure-theoretic averaging step, identification of exponential transforms with strip determinants, passage from distinct to repeated nodes by continuity, and spectral optimization over real covariances remain external. The polynomial result by itself gives no unconditional probability bound. Neither general repeated spectra nor a continuous-gain search is formalized.

Run `sh check.sh` with the pinned toolchain. The clean build checks the axiom reports and must reject six changes. These lower either safe tick by one, raise either failing tick by one, increase the example's leading coefficient by one and lower the multiplicity of the node 1 from three to two. The version and forbidden-source checks, the 21-module serial build and all 80 printed dependency reports use the Lean 4.19.0 distribution alone. The build compares the reports against [lean/AXIOMS.txt](lean/AXIOMS.txt). All dependencies are drawn from `propext`, `Classical.choice` and `Quot.sound`. No native evaluation supplies a proof.

Author dIHlHIb. The proofs, programs and text were written with heavy use of AI systems. No human expert or journal has reviewed this work.

Copyright 2026 dIHlHIb. Lean and shell code are MIT. This text is CC BY 4.0.
