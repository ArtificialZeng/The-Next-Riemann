"""Exact endpoint tests for twisted cubic matrices. Python 3.10+, no packages."""
from fractions import Fraction
from math import isqrt

PRIMES = (5, 7, 11, 13, 17, 19, 29, 31, 43, 61, 67)
SCALE = 10000  # endpoints for ||M||^2/p, with gap 1/SCALE


def kernel(p):
    assert p > 3 and all(p % a for a in range(2, isqrt(p) + 1))
    squares = {a*a % p for a in range(1, p)}
    eta = [0] + [1 if a in squares else -1 for a in range(1, p)]
    out = []
    for x in range(p):
        row = [0]*p
        n = [0]*p
        for w in range(p):
            y = (-w**3 - x*w) % p
            n[y] += 1
            row[y] = eta[w]
        for y, count in enumerate(n):
            if count != 1 or (4*x**3 + 27*y*y) % p == 0:
                row[y] = 0
        out.append(row)
    assert 2*sum(z*z for row in out for z in row) == (p-1)**2
    return out


def characters(p, order):
    # a+b*z in Z[z], z^2 = e*z - 1 and conjugate(z) = e-z.
    # order = 1 denotes the constant kernel, including at arguments zero.
    if order == 1:
        return 0, [(1, 0)]*p
    assert (p-1) % order == 0
    g = next(a for a in range(2, p) if len({pow(a, h, p) for h in range(p-1)}) == p-1)
    roots = {2: [(1, 0), (-1, 0)], 3: [(1, 0), (0, 1), (-1, -1)],
             4: [(1, 0), (0, 1), (-1, 0), (0, -1)]}[order]
    e = -int(order == 3)
    chi = [(0, 0)]*p
    for h in range(p-1):
        chi[pow(g, h, p)] = roots[h % order]
    assert len(set(chi[1:])) == order
    assert all(a*a + e*a*b + b*b == 1 for a, b in chi[1:])
    return e, chi


def gram(p, K, order, poly):
    e, chi = characters(p, order)
    V = []
    for x, row in enumerate(K):
        v = []
        for y, u in enumerate(row):
            a, b = chi[poly(x, y) % p]
            v.append((u*(a+e*b), -u*b))
        V.append(v)
    G = []
    for i, u in enumerate(V):
        r = []
        for v in V[:i+1]:
            # sum u_k conjugate(v_k) stored on/below diagonal
            a = b = 0
            for (x, y), (s, t) in zip(u, v):
                a += x*(s+e*t) + y*t
                b += y*s - x*t
            r.append((a, b))
        assert r[-1][1] == 0 and r[-1][0] >= 0
        G.append(r)
    return e, G


def above(e, G, p, t):
    # Sylvester's criterion and fraction-free Hermitian Schur complements.
    A = [[(p*t*(i == j)-SCALE*a, -SCALE*b) for j, (a, b) in enumerate(r)]
         for i, r in enumerate(G)]
    den = 1
    for k, row in enumerate(A):
        pivot, zero = row[k]
        assert zero == 0
        if pivot <= 0:
            return False
        for i in range(k+1, p):
            r = A[i]
            x, y = r[k]
            for j in range(k+1, i+1):
                a, b = r[j]
                s, h = A[j][k]
                u, r1 = divmod(pivot*a - x*(s+e*h) - y*h, den)
                v, r2 = divmod(pivot*b - y*s + x*h, den)
                assert r1 == r2 == 0
                r[j] = u, v
        den = pivot
    return True


def bounds(p, e, G):
    lo = 0
    hi = SCALE
    while not above(e, G, p, hi):
        lo, hi = hi, hi*2
    while hi - lo > 1:
        mid = (lo+hi)//2
        if above(e, G, p, mid):
            hi = mid
        else:
            lo = mid
    assert not above(e, G, p, lo) and above(e, G, p, hi)
    return lo, hi


def main():
    print("p twist lo hi for ||M||^2/p in [lo,hi) with width 1/10000")
    print("R_min uses only the listed twists at p, ||a||_2 ||b||_2 <= p per term")
    count = 0
    for p in PRIMES:
        K = kernel(p)
        cases = [(1, 'one', lambda x,y: 1),
                 (2, 'quad-diff', lambda x,y: x-y),
                 (2, 'quad-prod', lambda x,y: x*y+1),
                 (2, 'quad-form', lambda x,y: x*x+x*y+y*y+1)]
        for order in (3, 4):
            if (p-1) % order == 0:
                cases.append((order, str(order)+'-prod', lambda x,y: x*y+1))
        upper = 0
        for order, tag, poly in cases:
            e, G = gram(p, K, order, poly)
            lo, hi = bounds(p, e, G)
            upper = max(upper, hi)
            print(p, tag, Fraction(lo, SCALE), Fraction(hi, SCALE), flush=True)
            count += 1
        # Norm strictly below sqrt(p*upper/SCALE). Lower bounds by strict rounding.
        # At residual norm <= alpha*||K||, correlation >= (1-alpha)*mass.
        mass = (p-1)**2//2
        def terms(factor):
            return 1 + isqrt((SCALE*mass**2)//(factor**2*p**3*upper))
        print(p, 'R_min exact', terms(1), 'residual_norm_at_most_half', terms(2))
    print("verified", count, "intervals on", len(PRIMES), "primes")


if __name__ == "__main__":
    main()
