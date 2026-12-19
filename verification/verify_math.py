"""Reproduce finite checks for The Longest Arithmetic Progression in a Complex Product Set.

Python 3.11+ with the standard library. Run without -O.
No access to Hexagon and no third-party dependencies are required.
These finite checks do not prove any asymptotic statement.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod, isqrt

if not __debug__:
    raise RuntimeError("Run this checker without -O.")
getcontext().prec = 38
D = Decimal


def opening_example():
    B = {0, 1, -1, 2, -2, 3, 5, 7}
    assert len(B) == 8 and set(range(-7, 8)) <= {u*v for u in B for v in B}
    print("Eight factors cover all fifteen terms from -7 through 7.")


def row_scores():
    # Compare the closed product, the recurrence and the numerical bound
    # for exact rational inputs, including the endpoint y = 1/2.
    weights = {F(a, b) for b in range(2, 33) for a in range(1, b//2+1)}
    assert F(1, 2) in weights
    for y in sorted(weights):
        z = y/(1-y)
        value, step = F(0), F(1)
        for t in range(1, 21):
            f = 1 - prod(1/(1+z/j) for j in range(1, t+1))
            assert y*f+t*(1-y)*(f-value) == y
            assert 0 < f-value <= step
            assert f >= F(12, 25)*min(5, t-1)*y/(1+y)
            value, step = f, f-value
    print(f"Row scores passed for {len(weights)} rational weights and 20 support sizes each.")


def constants():
    # Coefficients of the product in the deterministic support bound.
    H5 = sum(F(1, i) for i in range(1, 6))
    assert H5 == F(137, 60)
    poly = [F(1)]
    for i in range(1, 7):
        poly = [a + b / i for a, b in zip(poly + [F(0)], [F(0)] + poly)]
    assert poly[1:3] == [F(49, 20), F(203, 90)]
    assert all(x > 0 for x in poly)
    assert poly[1] >= F(12, 5) and poly[2] >= 2
    a, b, c = F(12, 5), 2, F(2, 5)
    assert a-c == 2 and b-a*c == F(26, 25) and b*c == F(4, 5)
    assert b-a*c > b*c
    assert sum(F(7, 10) ** i / factorial(i) for i in range(4)) > 2
    assert F(12, 37)*(H5-F(7, 10)) == F(19, 37) > F(51, 100)
    kappa = D(12)/37*(D(137)/60 - D(2).ln())
    assert kappa > D("0.51")
    # Integrate the volume of uvw <= 1 in [0,5]^3 by using u,v first.
    # Slices have area 25 for w <= 1/25, then (1+log(25*w))/w.
    a = D(125).ln()
    volume = 1 + a + a*a/2
    constant = 3*volume/10
    assert D("5.245386") < constant < D("5.245387")
    print("Sparse-row lower coefficient", kappa)
    print("Cubic lower coefficient", constant)
    print("Balance coefficient", 27-2*constant)


def prime_table(n):
    ok = bytearray([1])*(n+1)
    ok[:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if ok[p]:
            ok[p*p::p] = bytes((n-p*p)//p+1)
    return [i for i, v in enumerate(ok) if v]


def tails():
    # Exponentiate D_h(N) so the factorial identity is checked in integers.
    primes = prime_table(350)
    for n in range(2, 351):
        for h in (1, 2, 3, 4, 6, 7, 12, n, n+1):
            kept = lost = 1
            for p in primes:
                if p >= n:
                    break
                q = p
                while q < n:
                    lost *= p**max(0, (n+q-1)//q-h)
                    kept *= p**sum(q <= (n-1)//u for u in range(1, h))
                    q *= p
            assert lost*kept == factorial(n-1)
    print("Exact factorial identity passed for 349 lengths and 9 cutoffs each.")


def signed_example(m, primes):
    # Signed extension of the Erdős basis with Chojecki's count.
    # All power cutoffs use integer comparisons.
    small = 1
    while (small+1)**5 <= m**3:
        small += 1
    U = set(range(1, small+1))
    U.update(p for p in primes if p <= m)
    for q in primes:
        if q**5 > m*m:
            break
        for r in primes:
            if q**3 <= m:
                if r**3 > m:
                    break
            elif r*q*q > m:
                break
            U.add(q*r)
    B = U | {-u for u in U if u*u <= m} | {0}
    assert len(B)-len(U) <= 1+isqrt(m)
    # Verify all positive products and obtain the negative ones by negating the smaller factor.
    covered = bytearray(m+1)
    covered[0] = 1
    big = sorted(U)
    for i, u in enumerate(big):
        if u*u > m:
            break
        assert -u in B
        for j in range(i, len(big)):
            v = big[j]
            if u*v > m:
                break
            covered[u*v] = 1
    assert all(covered), (m, covered.index(0))
    if m <= 600:
        assert set(range(-m, m+1)) <= {a*b for a in B for b in B}
    return len(U), len(B)


def intervals():
    bounds = list(range(1, 301)) + [3124,3125,3126,15624,15625,15626,
              32767,32768,32769,59048,59049,59050,100000,250000,1000000]
    for m in bounds:
        primes = prime_table(m)
        u, b = signed_example(m, primes)
    print(f"All {len(bounds)} basis tests passed. At M={m:,} the sizes are {u:,} and {b:,}.")


def rank(rows):
    # Sparse rational Gaussian elimination.
    basis = {}
    for row in rows:
        row = {k: F(v) for k,v in row.items() if v}
        while row:
            k = min(row)
            f = row[k]
            if k not in basis:
                basis[k] = {j:y/f for j,y in row.items()}
                break
            for j,y in basis[k].items():
                v = row.get(j, 0)-f*y
                if v:
                    row[j] = v
                else:
                    row.pop(j, None)
    return len(basis)


def poly_product(a,b):
    c = {}
    for i,x in a.items():
        for j,y in b.items():
            k = tuple(sorted(i+j))
            c[k] = c.get(k,0) + x*y
    return {k:x for k,x in c.items() if x}


def add(a,b):
    return {k:a.get(k,0)+b.get(k,0) for k in a.keys() | b.keys() if a.get(k,0)+b.get(k,0)}


def cubics():
    # Artificial bases with nonintegral prime coordinates. Build two forms
    # per target with a shared offset that varies with the target.
    primes = prime_table(100)
    for m in range(3,10):
        triples = list(combinations(range(m),3))
        for M in [150, 3000, 12000]:
            valid = [t for t in triples if prod(primes[i] for i in t)<=M]
            if not valid:
                continue
            cubes, squares, span = [], [], []
            for i,j,k in valid:
                x = {(i,):F(1), (j,):F(1), (k,):F(1)}
                a = {(i,):F(3,2),(j,):F(-1,3)}
                b = add(x,{l:-v for l,v in a.items()})
                aa, bb = poly_product(a,a), poly_product(b,b)
                squares.extend((aa,bb))
                cube = poly_product(poly_product(x,x),x)
                assert cube[i,j,k] == 6
                cubes.append(cube)
            for a in squares:
                for k in range(m):
                    span.append(poly_product(a,{(k,):F(1)}))
            r = rank(span)
            assert rank(cubes) == len(valid)
            assert r == rank(span+cubes)
            assert len(valid) <= r <= m*rank(squares)
    print("Cubic independence and span checks passed over the rationals.")


def rounding():
    # Keep exact ties. Modulo three, the inverse of two is two.
    def nearest(x):
        u, v = divmod(x.numerator, x.denominator)
        if 2*v == x.denominator:
            return x
        return F(u + (2*v > x.denominator))

    def mod3(x):
        assert x.denominator in (1, 2)
        return (x.numerator * pow(x.denominator, -1, 3)) % 3

    tested = ties = 0
    for q in range(1, 37):
        for a in range(-3*q, 3*q+1):
            x = F(a,q)
            for k in range(-3,4):
                y = F(k) - x
                u, v = nearest(x), nearest(y)
                assert u + v == k
                assert (mod3(u) + mod3(v)) % 3 == k % 3
                tested += 1
                ties += x.denominator == 2
    assert ties > 0
    print(f"Rounding preserved all {tested:,} integral pair sums, including {ties:,} ties.")


if __name__ == "__main__":
    opening_example()
    constants()
    row_scores()
    tails()
    cubics()
    rounding()
    intervals()
    print("PASS. Finite checks only.")
