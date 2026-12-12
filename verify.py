#!/usr/bin/env python3
"""Exact finite checks for the fourth-root construction. Lean proves existence.

Run without arguments for the checks, or pass a JSON array file (use - for
stdin). Coefficients start at degree zero. Array verification takes quadratic
time and linear space in the array length, counting integer operations.
"""

import argparse
import json
import sys
from fractions import Fraction as Q
from math import comb, isqrt, prod


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def mul(a, b, limit=None):
    """Ordinary convolution, optionally reduced modulo X**limit."""
    n = len(a) + len(b) - 1
    if limit is not None:
        n = min(n, limit)
    out = [0] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[: n - i]):
                out[i + j] += x * y
    return out


def power(a, exponent, limit=None, modulus=None):
    result = [1]
    while exponent:
        if exponent % 2:
            result = mul(result, a, limit)
            if modulus:
                result = [v % modulus for v in result]
        exponent //= 2
        if exponent:
            a = mul(a, a, limit)
            if modulus:
                a = [v % modulus for v in a]
    return result


def compose(a, b, limit):
    result = [0]
    for x in reversed(a):
        result = mul(result, b, limit)
        result[0] += x
    return result + [0] * (limit - len(result))


def grid(scale, steps, limit):
    """d_(scale*steps) in powers of d_scale, where d_s=(2-x^s-x^-s)/s²."""
    a = [0, 1]
    for j in range(1, min(steps, limit - 1)):
        a.append(a[-1] * Q(scale**2 * (j * j - steps**2), (2 * j + 2) * (2 * j + 1)))
    return a


def inverse_unit(a, limit):
    require(a[0] == 1, "unit constant")
    b = [1]
    for i in range(1, limit):
        b.append(-sum(a[j] * b[i - j] for j in range(1, min(i + 1, len(a)))))
    return b


def check_jets(t):
    # FourGrid and FourJets. Recover the inverse substitution one term at a time.
    p = t**3
    u = grid(1, t, 37)
    v = grid(t, t, 238)
    d = grid(t * t, t, 238)
    c = grid(t, t * t, 238)
    require(compose(d, v, 238) == compose(c, [0, 1], 238), "nested grids")
    w = [0, 1]
    for j in range(2, 12):
        w.append(-compose(u, w, j + 1)[j])
    require(compose(u, w, 12) == [0, 1] + [0] * 10, "inverse grid")

    k = power(inverse_unit(grid(1, p, 7)[1:], 6), 6, 6)
    g = power(compose(k, w, 12), 2, 12)
    f = mul(power(c, 6, 238), g, 238)
    # Middle cancellation in Q[u]/(u^238). Factor f - coarse^6*g by c - coarse.
    coarse = 5
    quotient = [1]
    for i in range(1, 6):
        quotient = mul(c, quotient, 238)
        quotient[0] += coarse**i
    recovered = mul([-coarse] + c[1:], mul(g, quotient, 238), 238)
    for i, x in enumerate(g):
        recovered[i] += coarse**6 * x
    require(recovered == f, "middle divided difference")
    require(compose(g, u, 12) == power(k, 2) + [0], "g pullback")
    require(compose(f, u, 12) == [0] * 6 + k, "f pullback")

    # Fine cancellation after clearing w^36. Keep the coarse variable independent.
    B, lam, delta = 3, 7, 11
    a = power(u[1:], 17, 19)
    ell = a[:7] + [delta]
    numerator = [0] * 36
    numerator[18] = B
    for i, x in enumerate(k):
        numerator[12 + i] -= 2 * B * coarse**6 * x
    for i, x in enumerate(a):
        numerator[17 + i] += lam * B**2 * coarse * (x - (ell[i] if i < 8 else 0))
    error = mul(numerator, numerator, 36)
    for i, (fi, gi) in enumerate(zip(compose(f, u, 12), compose(g, u, 12))):
        error[24 + i] += 4 * B**2 * coarse**6 * (fi - coarse**6 * gi)
    require(not any(error), "order-36 cancellation")
    return k


def check_baseline(p, k):
    # Shift the baseline by 6p-1 and remove negative powers using x*w=-(1-x)^2.
    poly = [0] * 11
    for j, kj in enumerate(k):
        for i, x in enumerate(power([-1, 2, -1], j)):
            poly[5 - j + i] += kj * x
    layer = [-Q(2, p**12) * x for x in mul(power([1] * p, 12), poly)]
    layer[6 * p - 1] += 1
    require(len(layer) == 12 * p - 1 and layer[-1], "baseline degree")
    for i in range(p):
        total = 0
        for b in range(-6, 6):
            index = (b + 6) * p - 1 + i
            actual = layer[index] if index >= 0 else 0
            weight = prod(Q(i + j * p, (j - b) * p) for j in range(-6, 6) if j != b)
            require(actual == int(i == b == 0) - Q(2, p) * weight, "interpolation")
            total += actual
            if i:
                require(total != 0, "nonzero prefix")
        require(total == int(i == 0) - Q(2, p), "cyclic reduction")


def check_orientation(t):
    # FourOrient uses the inverse of (1-X)^(238t-357) through degree 475.
    n = 238 * t - 357
    inverse = [comb(n + i - 1, i) for i in range(476)]
    require(mul(power([1, -1], n, 476), inverse, 476) == [1] + [0] * 475, "orientation inverse")
    # Substitute 1-1/(1-X) for X. The same inverse must become (1-X)^n.
    # The coefficient of X^j in (-X/(1-X))^i is (-1)^i binom(j-1,i-1).
    for j in range(1, 476):
        value = sum((-1) ** i * inverse[i] * comb(j - 1, i - 1) for i in range(1, j + 1))
        require(value == (-1) ** j * comb(n, j), "reverse orientation")


def check_square(t, x, prime):
    """Test the square identity (8) at a field point without expanding x^(t^3)."""

    def inv(z):
        return pow(z, -1, prime)

    def evaluate(poly, z):
        value = 0
        for coeff in reversed(poly):
            value = (value * z + coeff) % prime
        return value

    def reduce(poly):
        return [v % prime for v in poly]

    def rational(poly):
        return [v.numerator * inv(v.denominator) % prime for v in poly]

    def diff(n):
        X = pow(x, n, prime)
        return (2 - X - inv(X)) * inv(n * n) % prime

    P = t**3
    w, u, v, c = map(diff, [1, t, t * t, P])
    X, Z = pow(x, t, prime), pow(x, P, prime)
    B = (Z**5 + inv(Z**5)) % prime
    lam, gamma, delta = 7, 13, 11
    a, z = inv(lam), inv(2 * gamma)

    # Work in the truncated ring F_p[u]/(u^238) for the middle division.
    def product(*polys):
        out = [1]
        for poly in polys:
            out = reduce(mul(out, poly, 238))
        return out

    def add(*polys):
        out = [0] * 238
        for poly in polys:
            for i, val in enumerate(poly):
                out[i] += val
        return reduce(out)

    U = grid(1, t, 12)
    W = [0, 1]
    for i in range(2, 12):
        W.append(-compose(U, W, i + 1)[i])
    K = power(inverse_unit(grid(1, P, 7)[1:], 6), 6, 6)
    k = evaluate(rational(K), w)
    ell = evaluate(rational(power(U[1:], 17, 7)) + [delta], w)
    G = rational(power(compose(K, W, 12), 2, 12))
    C = rational(grid(t, t * t, 238))
    b_poly = product(*([C] * 6), G)
    b, g = evaluate(b_poly, u), evaluate(G, u)
    j = evaluate(rational(grid(t * t, t, 238)), v)
    vq = (c - j) * inv(v**238) % prime

    L6 = (B * (w**6 - 2 * c**6 * k) - lam * B**2 * c * w**5 * ell) % prime
    tau = product([2 * a], add(b_poly, product([-(c**6)], G)))
    term = product([c**5 * w**12], tau)
    rho = add([0] * 17 + [2 * L6], term)
    iota = add([0] * 17 + [L6], term)
    alpha = [0] * 34 + [lam * B**2 * c]
    y = product(
        [-inv(2) * a**3],
        rho,
        add(product(alpha, alpha), product([-(w**12)], alpha, iota), product([w**24], iota, iota)),
    )
    Q0 = add(
        product([0] * 102 + [-(B**6) * a**3], rho, iota, iota, iota), product([c**2], tau, y, y)
    )
    quotient = [1]
    for i in range(1, 6):
        quotient = add(product(quotient, C), [c**i])
    S = product([-2 * a], G, Q0, quotient)
    require(
        product(tau, Q0) == product(add([c], product([-1], C)), S), "middle division modulo u^238"
    )
    s = evaluate(S, u)

    # Compute the two orientations and the values of the exact quotients.
    e = 238 * t - 357
    Tstar = [comb(e + i - 1, i) % prime for i in range(476)]
    geom = [(-1) ** i * comb(t, i + 1) % prime for i in range(476)]
    Hstar = reduce(mul(power(geom, 476, 476, prime), Tstar, 476))
    theta = m = 0
    for xi, weight in [(inv(X), Z**10 + 2), (X, inv(Z**10))]:
        theta += weight * pow(xi, e, prime) * evaluate(Tstar, 1 - xi)
        m += weight * inv(t**476 * xi**119) * evaluate(Hstar, 1 - xi)
    theta, m = theta % prime, m % prime
    dtheta = (theta - B**2) * inv(u**238) % prime
    d = (theta * v**238 - u**238 * m) * inv(u**476) % prime

    # Evaluate the input directly. High powers of u discarded above must be
    # restored when evaluating Q0 and h, unlike the polynomial S.
    L = L6 * inv(w**6) % prime
    H = lam * B**2 * c * u**17 * inv(w**18) % prime
    tau = 2 * a * (b - c**6 * g) % prime
    T = w**6 * c**5 * tau * inv(u**17) % prime
    I = (L + T) * inv(H) % prime
    A = -(2 * L * T + T * T) * (1 - I + I * I) * inv(2 * H) % prime
    O = gamma * c * w**18 * theta * v**238 * inv(u**357) % prime
    Ob = gamma * c * w**18 * m * inv(u**119) % prime
    N = -z * c * w**18 * u**119 * vq * s * inv(B**14) % prime
    block = B**14 * (L + H + T + A + O - Ob + N) % prime
    rho = (2 * L6 * u**17 + c**5 * w**12 * tau) % prime
    iota = (L6 * u**17 + c**5 * w**12 * tau) % prime
    alpha = lam * B**2 * c * u**34 % prime
    y = -inv(2) * a**3 * rho * (alpha**2 - alpha * w**12 * iota + w**24 * iota**2) % prime
    Q0 = (-(B**6) * a**3 * u**102 * rho * iota**3 + c**2 * tau * y**2) % prime
    require((B**6 * u**119 * A - w**18 * c**2 * tau * y) % prime == 0, "A numerator")
    E = -(2 * L * T + T * T) * I**3 + A * A
    tau_Q0 = B**12 * u**238 * E * inv(w**36 * c**2) % prime
    require(tau_Q0 == tau * Q0 % prime, "E numerator")
    h = (tau_Q0 - (c - j) * s) * inv(u**238) % prime
    base = B**6 * w**18 * u**119 * (L + H + T + A) % prime
    D0 = ((u * inv(w)) ** 17 - ell) * inv(w**7) % prime
    F0 = (w**6 * k - b) * inv(w**12) % prime
    G0 = (k * k - g) * inv(w**12) % prime
    layers = (
        B**15 * (1 - 2 * (c * inv(w)) ** 6 * k)
        + lam * B**16 * c * w**6 * D0
        + B**14 * T
        + B**14 * A
        + gamma * B**14 * c * w**18 * u**119 * d
        + B**14 * N
    )
    require(block == layers % prime, "input layers")
    fine = B**28 * (
        2 * lam * B**3 * (w**6 - 2 * c**6 * k) * D0
        + lam**2 * B**4 * c * w**12 * D0**2
        + 4 * B**2 * c**5 * (c**6 * G0 - F0)
    )
    mid = (
        B**14 * c * w**36 * (B**2 * h - dtheta * (c - j) * s)
        + 2 * gamma * B**22 * d * base
        + gamma**2 * B**28 * c * w**36 * u**238 * d**2
    )
    outer = (
        -2 * z * B**8 * vq * s * (base - gamma * c * B**6 * w**36 * m)
        + z**2 * c * w**36 * u**238 * vq**2 * s**2
    )
    require(all(i % prime for i in (fine, mid, outer)), "degenerate test point")
    require(
        (block**2 - B**30 - c * (fine + mid + outer)) % prime == 0, "three-term square identity"
    )


def bounds(t):
    """Return degree interval and square weight upper bound from FourWide."""
    if t < 1000:
        raise ValueError("the family requires t >= 1000")
    p, q = t**3, 210**4 * t
    boxes = (474 * t + 25) + 313 * (4001 + 1904 * t) + 553 * 2401 * (4 * t + 1)
    wide = 3 * 327 + 651 * boxes
    weight = 2 * q + 627 + 3 * wide
    low, high = q * p, (q + 326) * p
    require(2 * (17 * t - 18) < p and q >= 165, "block and repetition sizes")
    require(low == (210 * t) ** 4 and high <= (210 * t + 1) ** 4, "degree interval")
    require(weight == 2 * q + 11_537_226_414 * t + 5_038_921_293, "box expansion")
    require(weight <= 74_000_000 * 210 * t, "linear support estimate")
    require(weight**4 <= 74_000_000**4 * low, "fourth-root estimate")
    return low, high, weight


def measure(a):
    if not isinstance(a, list) or not a or any(type(x) is not int for x in a):
        raise ValueError("expected a nonempty JSON array of integers")
    if 0 in a:
        raise ValueError(f"zero coefficient at index {a.index(0)}")
    return len(a) - 1, sum(x != 0 for x in mul(a, a))


def self_test(details=False):
    print("Dense polynomials with sparse squares")
    print("Goal: w < √n, where n is the degree of f and w counts nonzero terms in f².")
    print("\n1. Construction checks")
    require(mul([1, 2, -2], [1, 2, -2]) == [1, 4, 0, -8, 4], "convolution")
    require(measure([1, 2, -2]) == (2, 4), "square support")
    print("   PASS  Squaring a sample polynomial and counting its nonzero terms")
    # In Z = X^P, the repeated correction costs only three translates.
    for q in (2, 165):
        repeated = mul(power([1] * (q + 1), 2), [1, -2, 1])
        require(repeated == [1] + [0] * q + [-2] + [0] * q + [1], "repetition")
    print("   PASS  Repetition leaves only three copies of the correction")
    for t in (2, 3, 7):
        k = check_jets(t)
        if t <= 3:
            check_baseline(t**3, k)
    check_orientation(3)
    print("   PASS  Grid substitutions and cancellations on small exact examples")
    t = 352_381
    points = [(5, 1_000_000_007), (7, 998_244_353)]
    for x, prime in points:
        check_square(t, x, prime)
    print("   PASS  Both sides of equation (8) agree at two modular test points")

    low, high, weight = bounds(t)
    require(weight**2 < low, "strict Epoch inequality")
    print("   PASS  The fourth-root bound holds for this parameter")
    print(f"\n2. Strict inequality for t = {t:,}")
    print(f"   Upper bound on w        {weight:>22,}")
    print(f"   Lower bound on √n       {isqrt(low):>22,}")
    print(f"   Guaranteed gap √n − w   {isqrt(low) - weight:>22,}")
    print("   PASS  The bounds guarantee w < √n.")
    if details:
        print("\n3. Degree interval and modular tests")
        print(f"   Lower bound on n   {low:>42,}")
        print(f"   Upper bound on n   {high:>42,}")
        for x, prime in points:
            print(f"   Test point x = {x}    modulus = {prime:,}")
    print("\nPASS  All Python checks passed.")
    print("Lean proves the general theorem. Python checks the arithmetic for this case.")
    print("This run does not generate or read a coefficient array.")


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Examples
  python3 verify.py                       # Run the built-in checks
  python3 verify.py --details             # Also show the degree interval and test points
  python3 verify.py coefficients.json     # Test a polynomial from a file
  python3 verify.py - < coefficients.json # Read the same polynomial from stdin

For arrays, n is the degree and w counts nonzero coefficients in the square.
Exit codes are 0 for w² < n, 1 for w² >= n and 2 for invalid input.""",
    )
    parser.add_argument("file", nargs="?", help="JSON file of nonzero integers, or - for stdin")
    parser.add_argument("--details", action="store_true", help="show the full numerical bounds")
    args = parser.parse_args()
    if args.file is None:
        try:
            self_test(args.details)
        except AssertionError as exc:
            print(f"\nFAIL  Built-in check failed: {exc}", file=sys.stderr)
            return 1
        return 0
    if args.details:
        parser.error("--details applies only to the built-in checks")
    try:
        if args.file == "-":
            data = json.load(sys.stdin)
        else:
            with open(args.file, encoding="utf-8") as stream:
                data = json.load(stream)
        n, w = measure(data)
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))
    passed = w * w < n
    print("Polynomial from the supplied coefficients")
    print(f"  Degree of f (n)             {n:,}")
    print(f"  Nonzero terms in f          {n+1:,} of {n+1:,} (dense)")
    print(f"  Nonzero terms in f² (w)     {w:,} of {2*n+1:,}")
    print("\nThe target w < √n is equivalent to w² < n.")
    if passed:
        print(f"PASS  {w:,}² = {w*w:,} < {n:,}")
    else:
        print(f"FAIL  {w:,}² = {w*w:,} ≥ {n:,}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
