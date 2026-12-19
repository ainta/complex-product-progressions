"""Finite checks on the progression matrix for irreducible quadratics.

Python 3.11+, standard library, with assertions enabled. Finite valuations
are exact (stored doubled). Logarithmic identities use a tolerance of 1e-10.
The calculations are examples, not evidence of uniform asymptotic error terms.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import gcd, isqrt, log
from cmath import sqrt

if not __debug__:
    raise RuntimeError("Run this checker without -O.")


def factors(n):
    n = abs(n)
    assert n
    out = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] += 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n != 1:
        out[n] += 1
    return out


def v(n, p):
    if n == 0:
        return float("inf")
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def product_coordinates(a, b, c, triple):
    """Coefficients of a² times (i-x)(j-x)(k-x) modulo ax²+bx+c."""
    i, j, k = triple
    return (a*a*i*j*k - a*c*(i+j+k) - b*c,
            -a*a*(i*j+i*k+j*k) - a*b*(i+j+k) - b*b + a*c)


def relations(a, b, c):
    seen = {}
    for triple in combinations_with_replacement(range(1, 29), 3):
        key = product_coordinates(a, b, c, triple)
        if key in seen:
            yield seen[key], triple
        else:
            seen[key] = triple


def two_roots(p, delta, sums):
    """Construct the two rows of doubled valuations from the root separation.

    delta = 2 v_p(root_1 - root_2), sums[j] = v_p(P(j)) - v_p(a).
    Below the separation the two distances agree. Above it the smaller
    valuation equals delta/2. Nearer points belong to the same root as
    a chosen reference point exactly if they are closer than the separation.
    """
    anchor = next((j for j, s in enumerate(sums) if s > delta), None)
    rows = ([], [])
    for j, s in enumerate(sums):
        x = y = s
        if s > delta:
            x, y = 2*s - delta, delta
            if 2*v(j-anchor, p) <= delta:
                x, y = y, x
        assert x+y == 2*s
        assert min(x, y) <= delta
        if x != y:
            assert min(x, y) == delta
        rows[0].append(x)
        rows[1].append(y)
    return rows


def spacing(row, p, n, counts):
    """Check exact residue supports, discarded tails and nonmaximal entries."""
    S = tuple(j for j in range(1, n+1) if row[j])
    if not S:
        return S
    assert S == tuple(j for j in range(1, n+1) if (j-S[0]) % p == 0)
    best = max(S, key=row.__getitem__)
    for j in S:
        if j != best:
            assert row[j] <= 2*v(j-best, p)
    for subset in (S, [j for j in S if j % 7 != 2]):
        entries = sorted((row[j] for j in subset), reverse=True)
        for h in (1, 2, 4, 6):
            power, upper = p, 0
            while power < n:
                upper += max(0, 1 + (n-1)//power - h)
                power *= p
            assert sum(entries[h:]) <= 2*upper
            counts['tails'] += 1
    return S


def check(a, b, c, n, counts):
    disc = b*b - 4*a*c
    assert n >= 28 and a > 0 and gcd(a, b, c) == 1
    assert disc < 0 or isqrt(disc)**2 != disc
    J = range(1, n+1)
    vals = [factors(a*j*j+b*j+c) for j in range(n+1)]
    primes = sorted(set(factors(a)) | set(factors(disc)) | set().union(*vals))
    rels = list(relations(a, b, c))
    counts['relations'] += len(rels)
    roots = [(-b+sign*sqrt(disc))/(2*a) for sign in (1, -1)]
    height = (log(a) + sum(log(n+abs(x)) for x in roots))/2
    columns = [0.]*(n+1)
    group_weights = [0.]*(n+1)
    for root in roots:
        row = [0.] + [log((n+abs(root))/abs(j-root))/2 for j in J]
        assert min(row) >= -1e-12
        for left, right in rels:
            assert abs(sum(row[j] for j in left)-sum(row[j] for j in right)) < 1e-10
        for j in J:
            columns[j] += row[j]
    for p in primes:
        va, vd = v(a, p), v(disc, p)
        delta = vd - 2*va
        raw = two_roots(p, delta, [fj[p]-va for fj in vals])
        assert sum(min(0, row[0]) for row in raw) == -2*va
        assert delta-sum(min(0, row[0]) for row in raw) == vd
        if va:
            counts['nonintegral'] += 1
        clipped = [[max(0, t) for t in row] for row in raw]
        for j in J:
            assert all(min(0, row[0]) == min(0, row[j]) for row in raw)
            assert sum(row[j] for row in clipped) == 2*vals[j][p]
            if any(row[j] % 2 for row in clipped):
                counts['fractional'] += 1
        groups = defaultdict(list)
        for row in clipped:
            S = spacing(row, p, n, counts)
            if not S:
                continue
            counts['finite_rows'] += 1
            for left, right in rels:
                assert sum(row[j] for j in left) == sum(row[j] for j in right)
                counts['relation_rows'] += 1
            for j in S:
                columns[j] += row[j]*log(p)/4
            if not (va or vd):
                assert all(row[j] == 2*vals[j][p] for j in S)
            if (a,b,c,n,p)==(1,0,-2,97,7) and 3 in S:
                assert [row[j] for j in (1,2,3,10)] == [0,0,2,4]
                counts['example'] += 1
            if p*p > n and len(S) > 1:
                cap = min(2, row[S[0]])
                assert all(min(2, row[j]) == cap for j in S)
                assert sorted(row[j] for j in S)[:-1] == [cap]*(len(S)-1)
                groups[S].append(cap)
        # The paper's large-prime calculation needs p² > n. Use this direct
        # cutoff at small n, without assuming the asymptotic cutoff works here.
        assert sum(sum(t)**2 for t in groups.values()) <= 4*(2+vd)
        for S, terms in groups.items():
            counts['groups'] += 1
            counts['repeated'] += len(terms) > 1
            for j in S:
                group_weights[j] += sum(terms)*log(p)/(4*height)
    for j in J:
        assert abs(columns[j]-height) < 1e-10
        assert group_weights[j] <= 1+1e-10
    counts['columns'] += n


def main():
    example = (1, 0, -2)
    assert product_coordinates(*example, (1,1,10)) == (34,-23)
    assert product_coordinates(*example, (2,3,3)) == (34,-23)
    tests = (example, (1,-12,34), (1,0,-17), (1,0,-2*17**2),
             (1,0,19), (1,-8,13), (1,-34,287), (3,-10,14),
             (4,-4,-1), (4,0,-17), (13,-13,1), (17,1,-1), (19,1,17))
    counts = Counter()
    for poly in tests:
        for n in (37,97,127):
            check(*poly, n, counts)
    assert counts['example'] == 1 and min(counts['nonintegral'],counts['repeated'],
            counts['fractional'],counts['relation_rows']) > 0
    print("The worked identity has coordinates (34, -23). The 7-adic row is (0, 0, 1, 2).")
    print(f"Checked {len(tests)} quadratics at three lengths, with {counts['columns']:,} columns.")
    print(f"Checked {counts['finite_rows']:,} nonempty finite rows and {counts['tails']:,} discarded tails.")
    print(f"Checked {counts['relation_rows']:,} row identities from equal triple products.")
    print(f"Checked {counts['groups']:,} support groups including {counts['repeated']} repeated groups.")
    print("Nonintegral roots and fractional valuations occurred in the tests.")
    print("PASS. Finite quadratic examples only.")


if __name__ == '__main__':
    main()
