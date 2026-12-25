"""Exact finite checks for the two periodic Hann thresholds. Standard library only."""

import csv
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
from math import comb, prod


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def window():
    # Coefficients of 4w in Fourier coordinates. Covariance is their cyclic
    # autocorrelation. Use the shortest allowed transform as a wrap check.
    n = 39
    w = [2, -1] + [0] * (n - 3) + [-1]
    lag = [sum(v * w[(i + k) % n] for i, v in enumerate(w)) for k in range(n)]
    require(lag == [6, -4, 1] + [0] * (n - 5) + [1, -4], "taper")
    cells = list(range(-18, -2)) + list(range(3, 19))
    require(all(lag[k] == 0 for k in cells), "guard")
    a = [[lag[i - j] for j in cells] for i in cells]
    j = [row[:16] for row in a[:16]]
    require(a == [row + [0] * 16 for row in j] +
            [[0] * 16 + row for row in j], "strips")
    scale = len(cells) * lag[0]
    ix = range(len(a))
    s2 = F(sum(a[i][k] ** 2 for i in ix for k in ix), scale**2)
    s3 = F(sum(a[i][k] * a[k][l] * a[l][i]
               for i in ix for k in ix for l in ix), scale**3)
    require((scale, s2, s3) == (192, F(271, 4608), F(581, 147456)), "moments")
    print("sum h^2 =", s2, "  sum h^3 =", s3)
    return j, scale, s2, s3


def shifted_derivative(r, k, center):
    # (-1)^k e^x x^(k-r) times the kth derivative of x^r e^-x.
    # Expand by the Leibniz rule, keeping all coefficients in x-center.
    return [sum((-1)**i * comb(k, i) * prod(range(r-i+1, r+1))
                * comb(k-i, j) * center**(k-i-j) for i in range(k-j+1))
            for j in range(k+1)]


def verify_signs(lo, hi, ds, s2, s3):
    def mean_floor(u):
        return 4 * lo * u / (1 + F(4, 3) * lo * u * s2)

    center = mean_floor(F(1, 2))
    for r in range(3, 7):
        first, second, third = (shifted_derivative(r, k, center) for k in (1, 2, 3))
        require(min(first + second) > 0, ("first/second", r))
        d = (F(0), *ds)[r-3]
        xb = [center * b + a for a, b in zip([0] + second, second + [0])]
        require(all(c >= d * b for c, b in zip(third, xb)), ("third", r))
    require(min(shifted_derivative(6, 3, mean_floor(F(2, 3)))) >= 0, "large rate")
    d1, d2, d3 = ds
    require(0 <= d1 < 1 and 0 <= d2 < 1 and d3 <= 0, "factor directions")
    q = hi**3 * s3 * (1-d1) * (1-d2/3) * (1-2*d3/3)
    require(q < 1, "reference variation")
    print("gain interval", lo, "to", hi, "  Q =", q)
    return q


# Polynomials have ascending integer coefficients.
def add(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        c[i] += v
    return c


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i+j] += v*w
    return c


def strip_determinant(a):
    # det(I + z J) by signed partial permutations. Drop a state if a
    # skipped column lies to the left of the band of every remaining row.
    states = {0: [1]}
    for i, row in enumerate(a):
        new = {}
        for mask, p in states.items():
            for j, value in enumerate(row):
                if not value or (mask >> j) & 1:
                    continue
                used = mask | (1 << j)
                if i >= 2 and (used >> (i-2)) & 1 == 0:
                    continue
                sign = (-1) ** bin(mask >> (j+1)).count("1")
                term = mul(p, [sign * int(i == j), sign * value])
                new[used] = add(new.get(used, []), term)
        states = new
    return states[(1 << len(a)) - 1]


def small_det(columns):
    n = len(columns)
    return sum((-1)**sum(row[i] > row[j] for i in range(n) for j in range(i+1, n))
               * prod(columns[j][r] for j, r in enumerate(row))
               for row in permutations(range(n)))


def probability(det, scale, gain, test, training=None):
    # Evaluate the top coefficient of the interpolation remainder over Q[x] modulo P.
    # Use the SAME units for both spectra. Zero modes are omitted.
    test = [v for v in test if v]
    training = test if training is None else [v for v in training if v]
    require(sum(test) == sum(training) > 0 and min(test+training) > 0, "trace")
    k = len(test)
    poly = [1]
    for v in test:
        poly = mul(poly, [-v, 1])

    def reduce_poly(a):
        p = list(a)
        while len(p) > k:
            top = p.pop()
            start = len(p) - k
            for i in range(k):
                p[start+i] -= top * poly[i]
        return p + [0] * (k - len(p))

    b = scale * gain.denominator
    degree = len(det) - 1
    denom = [1]
    for v in training:
        # det(b*x*I + gain.numerator*v*J)
        strip = [d * (gain.numerator*v)**i * b**(degree-i)
                 for i, d in enumerate(det)][::-1]
        factor = reduce_poly(strip)
        denom = reduce_poly(mul(denom, mul(factor, factor)))
    m = 2 * degree * len(training)
    rhs = reduce_poly([0]*(m+k-1) + [b**m])
    columns = [reduce_poly([0]*i + denom) for i in range(k)]
    return F(small_det(columns[:-1] + [rhs]), small_det(columns))


def main():
    j, scale, s2, s3 = window()
    det = strip_determinant(j)
    require(len(det) == 17 and det[:2] == [1, 96] and min(det) > 0, "determinant")
    # Exercise one-node and repeated-node cases, including the reversal at gain one.
    require(probability(det, scale, F(0), [3, 1, 1, 1]) == 1, "zero gain")
    single = sum(F(d, scale**i) for i, d in enumerate(det))
    require(probability(det, scale, F(1), [1]) == 1/single**2, "one node")
    flat = probability(det, scale, F(1), [1, 1, 1])
    peak = probability(det, scale, F(1), [3, 1, 1, 1])
    require(F(".418055") < peak < F(".418065") < F(".429585") < flat < F(".429595"),
            "reversal at one")

    rows = [
        ("5.75", "5.76", (F(1, 3), F(0), F(-1)), 4),
        ("8.64", "8.65", (F(3, 5), F(1, 3), F(0)), 6),
    ]
    with Path(__file__).with_name("benchmarks.csv").open(encoding="ascii", newline="") as f:
        data = list(csv.DictReader(f))
    require(len(data) == len(rows), "benchmark count")
    for (low, high, ds, exponent), stored in zip(rows, data):
        q = verify_signs(F(low), F(high), ds, s2, s3)
        require(q == {4: F(5229, 6250), 6: F(3008253577, 3317760000)}[exponent],
                "certificate transcription")
        target = F(1, 10**exponent)
        unit = 10**8
        require((F(low), F(high), target) ==
                tuple(F(stored[key]) for key in ("gain_low", "gain_high", "alpha")),
                "stored model")
        spike = [3, 1, 1, 1]

        def residual(tick):
            return probability(det, scale, F(tick, unit), spike) - target

        a, b = int(F(low)*unit), int(F(high)*unit)
        require(residual(a) > 0 > residual(b), "initial interval")
        while b - a > 1:
            mid = (a+b)//2
            if residual(mid) > 0:
                a = mid
            else:
                b = mid
        require(residual(a) > 0 > residual(b), "strict bracket")
        require((F(a, unit), F(b, unit)) ==
                (F(stored["last_unsafe"]), F(stored["first_safe"])), "stored bracket")
        print("target", target)
        for tick in (a, b):
            # Float conversions only for presentation of probabilities.
            print(f"  {tick//unit}.{tick%unit:08d}  tail minus target {float(residual(tick)):+.10e}")
        u = F(b, unit)
        for name, p in [
                ("rank_one", probability(det, scale, u, [1])),
                ("cap_only", probability(det, scale, u, [2, 1, 1])),
                ("unshared", probability(det, scale, u, spike, [2, 2, 2]))]:
            require(target < F(stored[name+"_lo"]) < p < F(stored[name+"_hi"]), name)
            print(f"  {name} at upper endpoint {float(p):.10g}")

        # Feasible comparisons with collisions, zero modes, an interior point,
        # and a rational reflection approaching the extremizer on the sphere.
        # Reflect (3,1,1,1) across the plane normal to (1,100,-100,-1).
        worst = residual(b) + target
        for v in ([1, 1, 1], [1, 1, 1, 1], [7, 4, 3, 2],
                  [3*10001-2, 10001-200, 10001+200, 10001+2]):
            require(3*sum(x*x for x in v) <= sum(v)**2, "feasibility")
            require(probability(det, scale, u, v) < worst, "competitor")
    print("PASS")


if __name__ == "__main__":
    main()
