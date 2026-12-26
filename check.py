"""Check Hilbert coefficients by divisibility and verify product depths.

Standard-library Python >= 3.10. All tests use exact integer arithmetic.
The mathematical proofs do not depend on these examples.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
from random import Random


def require(test, diagnostic):
    if not test:
        raise ArithmeticError(diagnostic)


@cache
def monomials(n, degree):
    """Exponent tuples in n variables."""
    if n == 1:
        return ((degree,),)
    return tuple((a,) + rest for a in range(degree + 1)
                 for rest in monomials(n - 1, degree - a))


def block(n, d, gaps, limits):
    tuples = [i for i in combinations_with_replacement(range(1, n+1), d)
              if all(a <= b for a, b in zip(i, limits))
              and all(b-a >= c for a, b, c in zip(i, i[1:], gaps))]
    generators = [tuple(t.count(i) for i in range(1, n+1)) for t in tuples]
    counts = Counter(n + 1 + sum(gaps) - i[-1] for i in tuples)
    require(all(counts[j] >= counts[j+1] for j in range(min(counts), n)), counts)
    tested = 0
    for k in range(5):
        direct = 0
        for v in monomials(n, d+k):
            tested += 1
            if any(all(a <= b for a, b in zip(u, v)) for u in generators):
                direct += 1
        predicted = sum(w * comb(j+k-1, k) for j, w in counts.items())
        require(predicted == direct, (n, d, gaps, limits, k, predicted, direct))
    total = sum(counts.values())
    mu = Fraction(sum(j*w for j, w in counts.items()), total)
    full = tuple(n - sum(gaps[i:]) for i in range(d))
    if limits == full:
        shift = sum(gaps)
        require(mu == shift + Fraction(n-shift+d, d+1), (mu, full, gaps))
    return (n, counts, mu), tested


def check_product(blocks):
    """In the adjusted series terms with nonnegative exponent vanish after p.
    Terms with negative exponent are positive in every degree.
    """
    weights = Counter({0: 1})
    for _, counts, _ in blocks:
        mixed = Counter()
        for j, a in weights.items():
            for k, b in counts.items():
                mixed[j+k] += a*b
        weights = mixed
    p = int(sum(mu for _, _, mu in blocks))

    def coefficient(depth, k):
        return sum(a * ((-1)**k * comb(depth-j, k) if depth >= j
                        else comb(j-depth+k-1, k))
                   for j, a in weights.items())

    require(all(coefficient(p, k) >= 0 for k in range(p+1)), (p, weights))
    require(coefficient(p+1, 1) < 0, (p, weights))
    return p - sum(int(mu) for _, _, mu in blocks)


def main():
    checked = 0
    samples = []
    for n in range(1, 6):
        for d in range(1, 5):
            for limits in combinations_with_replacement(range(1, n+1), d):
                ranges = [range(b-a+1) for a, b in zip(limits, limits[1:])]
                for gaps in product(*ranges):
                    case, tested = block(n, d, gaps, limits)
                    checked += tested
                    samples.append(case)
    print(f"Checked {len(samples)} individual blocks and {checked} monomial memberships.")
    rng = Random(27122026)
    for case in samples:
        require(check_product([case]) == 0, case)
    gains = Counter()
    for r in range(2, 9):
        for _ in range(1000):
            gain = check_product(rng.choices(samples, k=r))
            require(0 <= gain < r, (gain, r))
            gains[gain] += 1
    print("Mixed products checked:", sum(gains.values()))
    print("Counts by gain over the sum of the individual depths:", dict(sorted(gains.items())))
    print("PASS. All Hilbert coefficients and product-depth tests agreed.")


if __name__ == "__main__":
    main()
