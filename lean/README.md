# Lean guide

Run `sh check.sh` in the package root with Lean 4.19.0 on PATH or set `LEAN` to the executable. The checker copies the toolchain pin and the sources into a fresh directory. It checks the version, scans sources, builds all modules serially, compares the printed dependency reports to [AXIOMS.txt](AXIOMS.txt), and verifies that six deliberately changed claims fail at their proofs. No external Lean packages are needed.

## Real spectra

[Geometry.lean](Geometry.lean) gives the geometric step in Section 5 of the [paper](../paper.pdf). In the namespace `Hann.Spectrum`, `Sorted a b c m` means four nonnegative real weights in increasing order, allowing ties, with sum four and three times the squared sum at most sixteen. Here the squared sum means a²+b²+c²+m². For **every** positive tolerance, `onlyStar` says that the only spectrum without either of the following changes is (2/3, 2/3, 2/3, 2).

* When the inequality is strict, `pair` transfers a positive amount from a to m, keeps the new pair positive and reduces its product.
* When a < c, `triple` holds b fixed and preserves the sum and squared sum of the other three entries. It raises their product. The new entries x, y, z satisfy a < x < y < c ≤ m < z, with 0 < x < 1 and y > 2/3. The positions of x and y relative to b may change.

Both constructions keep the spectrum feasible and change each coordinate by less than the tolerance. [Variations.lean](Variations.lean) gives a direct formula. For a small positive h set r = (m−c+h)/(c−a), v = h/(r²+r+1), t = rv. Add t to a, subtract t+v from c and add v to m. The proof checks the moment identities and the shifted cubic at every real argument. `gainOrder` compares the product increments for any two such choices with ordered new maxima.

[Real cap and equality proofs](Spectrum.lean) include zero modes. The examples in [Geometry.lean](Geometry.lean) cover the spike, all equal weights and (0, 4/3, 4/3, 4/3). The last has a zero and a repeated largest eigenvalue.

The `Grid` modules adapt dIHlHIb’s MIT-licensed real-number construction and ring tactic from reliability-roots-high-connectivity. Real numbers are Cauchy sequences of rationals modulo equality in the limit. The tactic builds kernel proofs by the reflection theorem `RelRoots.Refl.sound`.

## The mean inequality

[Tilt.lean](Tilt.lean) proves the weighted sum bound in equation (2) for real weights. The proof applies a squared-difference inequality to each product of a receiver and reference weight. It sums over the four receivers and the whole reference list, then uses the moment cap. `etaMono` permits lowering the argument from ut to a nonnegative v, and `tiltMean` allows a nonnegative conditioning shift uz. `exampleMean` includes zero weights. The list is general, so the theorem also applies to the two copies of the scaled strip spectrum when its nonnegativity and unit mass have been established.

## Integer calculations

[Comparison.lean](Comparison.lean) includes separation, moments, coefficient checks for the tilted signs and exact comparison factors. [Polynomial.lean](Polynomial.lean), [Degree.lean](Degree.lean), [Lagrange.lean](Lagrange.lean), [Weights.lean](Weights.lean) and [Fractions.lean](Fractions.lean) handle divisibility, interpolation, partial fractions and the leading-coefficient identity. [Strip.lean](Strip.lean) connects the strip determinant to the four residues. [Interpolation.lean](Interpolation.lean), [Coefficient.lean](Coefficient.lean) and [Cutoffs.lean](Cutoffs.lean) check the repeated-node calculation and the four endpoint signs.

The real changes above specify the direction of a product change. Proving that each changes the **false-alarm probability** in the required direction still needs the distribution and derivative arguments. See [STATUS.md](../STATUS.md) for the remaining analytic steps and the premises of the grid theorems.

Author dIHlHIb. Lean and shell code are MIT licensed. Text is CC BY 4.0. Written with heavy AI use and without human expert or journal review.
