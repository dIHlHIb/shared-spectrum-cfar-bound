# Sharp CA-CFAR gains for a periodic Hann window

Use these gains to set a false-alarm limit for one frequency bin in a four-receiver detector. The test and all 32 reference bins must share the same population receiver covariance R, with **(tr R)² / tr(R²) ≥ 3**. This limits how strongly the receivers can act as a single channel. The guarantee also requires the Gaussian noise model and periodic Hann window below.

GitHub user dIHlHIb · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact check](check.py)

## Prior work and contribution

[Laroussi and Barkat](https://doi.org/10.1007/978-0-387-72500-0_3) calculated finite-reference false-alarm probabilities with a specified pulse correlation model. [Al-Naffouri and Hassibi](https://authors.library.caltech.edu/records/m3cnh-t5067) evaluated distributions of Gaussian quadratic-form ratios. [Bakirov](https://www.mathnet.ru/eng/tvp3461) treated ratio extrema under equal means and used transform differentiation to vary pairs of weights. The [trace bound of Wolkowicz and Styan](https://www.math.uwaterloo.ca/~hwolkowi/henry/reports/PAPER31.pdf) already gives the largest possible receiver eigenvalue and its equality case.

Here a change in receiver eigenvalues affects the test power **and** the reference mean. We prove that the same covariance spectrum maximizes the false-alarm probability in two gain intervals, despite opposing changes in the two sides. The ordering required by [Hallman's signed comparison](https://arxiv.org/pdf/2411.15454) fails on admissible spectra. The search found no earlier proof of this joint optimum. Priority remains provisional.

## How to set the threshold

The cell-averaging constant false alarm rate (CA-CFAR) rule needs neither the full covariance spectrum nor the common noise level.

Sum the four squared complex magnitudes at each bin. Average the 32 reference powers to get Z. Flag the test bin if its summed power strictly exceeds the safe gain times Z, in linear units.

| Per-cell limit | Last failing gain on the grid | First safe gain on the grid |
|---|---:|---:|
| 0.0001 | 5.75333024 | **5.75333025** |
| 0.000001 | 8.64674471 | **8.64674472** |

The grid step is 0.00000001. Each real cutoff lies strictly between the two entries. Rounding a cutoff down can break the guarantee.

### Required null model

* Take N ≥ 39 independent, identically distributed, zero-mean, proper complex Gaussian four-vectors. All times have the same population receiver covariance R of positive trace.
* Apply the periodic Hann taper (1 − cos(2πn/N))/2 for n = 0 through N − 1 and take an N-point DFT without padding. Use all offsets from −18 through −3 and +3 through +18 modulo N. The test is independent of the training vector. The training bins within each strip are correlated.
* Require (tr R)² / tr(R²) ≥ 3. Equal variances with absolute pairwise correlations at most 1/3 suffice. After normalizing the trace to four, diagonal entries one and all off-diagonal entries 1/3 realize the worst spectrum (2, 2/3, 2/3, 2/3).

The maximizing spectrum is proved for gains in [5.75, 5.76] and [8.64, 8.65]. Monotonicity of each tail makes the threshold conclusions global for the two requested limits.

## Reproduce

Run this command in the package directory with Python 3.9 or later. It uses the standard library, reads only the included test data, and should finish in seconds with `PASS`.

```sh
python3 -IB check.py
```

The program constructs the strip covariance from the taper, checks all shifted polynomial signs and both comparison factors, and computes the determinant by signed partial permutations. It uses polynomial remainders to handle repeated eigenvalues exactly. It bisects each interval on the decimal grid and checks both endpoint signs. The proof in the paper covers the continuum of covariances.

[benchmarks.csv](benchmarks.csv) records the intervals, design limits and expected grid crossings. Its remaining columns enclose the probabilities at the safe endpoints in three modified models. The checks use exact rational comparisons. Only printed probability approximations use floating point.

To rebuild the PDF separately, run `pdflatex -interaction=nonstopmode -no-shell-escape paper.tex` twice in a scratch copy. The paper uses Latin Modern with T1 encoding.

## Lean checks

The theorem on the worst covariance spectrum and the safe gains is **not** proved in Lean. The Gaussian reduction, the spectral optimum over real covariances, monotonicity in the gain and the identification of the false-alarm probability with the interpolation formula remain analytic. Run `sh check.sh` with Lean 4.19.0 on PATH, or set `LEAN` to the executable. Only the Lean distribution is needed. The [Lean guide](lean/README.md) explains the statements, examples and build.

Lean proves the real spectral geometry in Section 5. For any positive tolerance, every admissible spectrum except (2, 2/3, 2/3, 2/3) up to order permits one of the two specified changes within that tolerance. A two-weight transfer reduces the pair product. A three-weight change increases the triple product while preserving both the sum and the sum of squares. The proof handles zero and repeated eigenvalues. Lean also proves the weighted-sum inequality in (2) for every admissible real spectrum and every nonnegative normalized list of reference weights, including a nonnegative conditioning shift. The identification of that sum with the tilted mean and the sign of the probability change remain open in Lean.

The kernel verifies the strip moments, and the Taylor coefficient signs and comparison factors in Sections 4–5. For Section 6 it proves the cleared simple-fraction identity, and that the sum of survival weights times supplied transform values is the leading interpolation coefficient. It constructs the interpolating polynomial, up to a positive common denominator, at any nonempty list of distinct integer nodes where the denominator is positive.

For the scaled extremal spectrum (3, 1, 1, 1) it proves that polynomial congruence modulo (X−1)³(X−3) is equivalent to the four equations used in the computation. It proves the strict signs of the cubic coefficient at all four ticks. The minimum-grid conclusions assume monotonicity and identification of safety with that coefficient at the two endpoints of each bracket. [Coverage and theorem names](STATUS.md).

## Limits

A sample estimate by itself cannot guarantee the population inequality. Without any covariance restriction the all-ones covariance (`rank_one`) gives about 0.006925 and 0.000880 false alarms per tested cell at these gains. Even a largest eigenvalue at most two after normalization allows (2, 1, 1, 0) (`cap_only`), which fails both limits. The `unshared` check keeps the maximizing test spectrum and switches only the training receiver spectrum to (4/3, 4/3, 4/3, 0). That also breaks both limits.

This is a model bound on one null decision. It gives no field validation, target detection probability or whole-scan guarantee. Other windows, changes of covariance, dependence between test and training, interference and finite-precision implementation require separate analysis.

## Review and licensing

Proofs, programs and text were produced with heavy use of AI systems. Two independent AI reviews re-derived the proof and checked the gains with separate exact programs. No human expert or journal has reviewed this work.

The [license](LICENSE) is MIT for code and CC BY 4.0 for text and test data. [Citation metadata](CITATION.cff).
