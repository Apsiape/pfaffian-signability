"""Check Proposition 3 and the oracle algorithm on small rational pairs.

All arithmetic is exact. Enumeration supplies both the reference answer
and a separating basis for a proposed signing. Python 3.10+, no packages.
"""
from fractions import Fraction
from itertools import combinations
from random import Random
from collections import Counter

def det(matrix, columns):
    a = [[row[j] for j in columns] for row in matrix]
    value = Fraction(1)
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return Fraction(0)
        if k != j:
            a[j], a[k] = a[k], a[j]
            value = -value
        value *= a[j][j]
        for i in range(j + 1, len(a)):
            multiplier = a[i][j] / a[j][j]
            for h in range(j, len(a)):
                a[i][h] -= multiplier * a[j][h]
    return value

def bases(A, P):
    for J in combinations(range(len(A[0])), len(A)):
        z = det(A, J) * det(P, J)
        if z:
            yield sum(1 << j for j in J), z

def constant(data, signs):
    return len({-v if (s & signs).bit_count() % 2 else v for s, v in data}) <= 1

def possible(data, n):
    return any(constant(data, x) for x in range(1 << n))

def separate(data, n):
    if not data:
        return "vacuous"
    pivot = {}
    anchor, v = data[0]
    used = [data[0]]
    while True:
        x = 0
        for j in sorted(pivot, reverse=True):
            row, rhs = pivot[j]
            if (x & row).bit_count() % 2 != rhs:
                x |= 1 << j
        bad = next(((s, z) for s, z in data if not constant([data[0], (s, z)], x)), None)
        if bad is None:
            assert possible(data, n)
            return "signable"
        s, z = bad
        if abs(v) != abs(z):
            assert not possible([data[0], bad], n)
            return "unequal"
        used.append(bad)
        assert len(used) <= n + 1
        row, rhs = anchor ^ s, int((v < 0) != (z < 0))
        assert row.bit_count() % 2 == 0
        while row:
            j = (row & -row).bit_length() - 1
            if j not in pivot:
                pivot[j] = (row, rhs)
                break
            old, b = pivot[j]
            row ^= old
            rhs ^= b
        if not row:
            assert rhs and not possible(used, n)
            return "inconsistent"

rng = Random(151017)
counts = Counter()
for trial in range(600):
    r = rng.randrange(1, 4)
    n = rng.randrange(r, 8)
    def matrix():
        return [[Fraction(rng.randrange(-2, 3), rng.randrange(1, 4))
                 for _ in range(n)] for _ in range(r)]
    A, P = matrix(), matrix()
    if trial % 3 == 0:
        # Generate incidence and partition columns to favor equal magnitudes.
        for j in range(n):
            u, v = rng.sample(range(r + 1), 2)
            color = rng.randrange(r)
            for i in range(r):
                A[i][j] = Fraction((i == u) - (i == v))
                P[i][j] = Fraction(i == color)
    data = list(bases(A, P))
    status = separate(data, n)
    assert possible(data, n) == (status in {"signable", "vacuous"})
    counts[status] += 1
assert len(counts) == 4
print("Rational pairs checked against all column signings:", sum(counts.values()))
for s in sorted(counts):
    print(s, counts[s])
