# Lean 4.19.0 coverage

The theorem in Section 1 is **not** proved in Lean. Missing are the Gaussian reduction, the spectral optimum over real covariances, monotonicity in the gain and the identification of the false-alarm probability with the interpolation formula. The table lists the steps that are proved. All integer comparisons use exact products. The grid denominator is 100000000.

| Claim | Status | Lean name and scope |
|---|---|---|
| Guard and opposite-strip separation, N ≥ 39 | PROVED | `Comparison.guard` for magnitudes from 3 through 18, including wraparound |
| Two strip moments | PROVED | `Comparison.moments` sums the entries of J in the trace products |
| Trace bound and equality cases | PROVED in part | `Comparison.cap` and `Comparison.saturation` for arbitrary common integer units. A zero or half the trace forces the other three equal. If the other three agree and the constraint is tight, the positive fourth is three times each. |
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
| Gaussian reduction, spectral maximization over real covariances, real roots | NOT covered | No distribution theory, differentiation, tilt, continuity or proof identifying the cubic with the tail |
| Sensitivity models of Section 8 | NOT covered | The endpoint calculation uses the shared extremal spectrum only |

## What is computed

`Hann.laplace` expands the 16 by 16 strip by the first remaining row, omitting zeros. `Hann.Jet` carries the three coefficients about 1 and the value at 3. These operations directly define the computation. The polynomial proof verifies that omitting these terms preserves the residues of the full expansion. Two strips and the scaled spectrum (3,1,1,1) give the denominator. The numerator uses 8515 = 131 × 130 / 2. `Hann.sound` checks a fraction-free witness against all four equations, then applies `Hann.uniqueLead` to compare it with any other witness.

`Comparison.spike` verifies the extremal spectrum in units of 2/3. Examples after it instantiate both D chains and the shortest transform. Each endpoint supplies its own solution. `Hann.stepExample` supplies a consistent monotone predicate for either pair.

## Reading the new statements

Names in this section are in `Hann.Poly`. Polynomials are expressions built from integer constants, X, sums, negation and products. Divisibility requires a single polynomial quotient and equality at **all** integer arguments. `divide` proves the synthetic division identity at every integer node. `coeff` reads coefficients by repeated division by X. The repeated-node proof derives the first three coefficients by successive divisions by X−1 and then divides by X−3. Conversely a polynomial vanishing everywhere has zero residues, including at the repeated node.

For distinct nodes l, write P for the product of X−a. At a node a, `slope` is the product of differences with the other nodes. Given numerator n and denominator d positive at the nodes, the weights divided by the common scale equal n(a)/(d(a)P′(a)). The constructed polynomial is the sum of the scaled weights times P/(X−a). `exampleNodes` checks nodes 1 and 3. The distinct-node result takes integer coordinates, with no restriction on their number.

For `averaging`, the numerator has the special form X^(k−1)e(X). The simple fractions are cleared against the product of t+s·a for all nodes a, with s any nonzero integer and t any integer. At t=1 these are the test transform's linear factors. Homogeneity allows nonzero rational arguments by scaling. At each node the survival weight times e(a)/d(a) is the interpolation weight, with the same common denominator. The theorem identifies the resulting sum with the leading coefficient. This takes the transform values as inputs. It does not invert a Laplace transform or exchange an integral with a sum.

For the scaled extremum, `D` uses one squared strip at 3p and three at p. `N` is B¹²⁸ X¹³¹. `Remainder` uses d times the translated cubic numerator minus n times its positive denominator. `examplePolynomial` checks X³ over 1. Every endpoint theorem provides a solution and constrains all solutions.

The measure-theoretic averaging step, identification of exponential transforms with strip determinants, passage from distinct to repeated nodes by continuity, and spectral optimization over real covariances remain external. The polynomial result by itself gives no unconditional probability bound. Neither general repeated spectra nor a continuous-gain search is formalized.

Run `sh check.sh` with the pinned toolchain. The clean build checks the axiom reports and must reject six changes. These lower either safe tick by one, raise either failing tick by one, increase the example's leading coefficient by one and lower the multiplicity of the node 1 from three to two. No native_decide is used.

Copyright 2026 dIHlHIb. Lean and shell code are MIT. This text is CC BY 4.0.
