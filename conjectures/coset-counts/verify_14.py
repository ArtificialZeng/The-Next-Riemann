"""Audits for conjecture 11. Python 3.10+, standard library, no random input."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def field(p):
    assert p > 2 and all(p % h for h in range(2, isqrt(p)+1))
    n = p-1
    for g in range(2,p):
        log = {pow(g,i,p):i for i in range(n)}
        if len(log) == n:
            return g,log
    raise AssertionError


def discrepancy(count,m,N):
    """Exact square of |count - N/m| divided by 1+N/m."""
    return Fraction((m*count-N)**2, m*(m+N))


def extreme(hist,m,N):
    assert sum(hist.values()) == N and len(hist)<=m
    lo = 0 if len(hist)<m else min(hist.values())
    hi = max(hist.values())
    return max((discrepancy(c,m,N), c) for c in [lo,hi])


def all_planes(p):
    # All sublattices of Z^2 containing nZ^2, in column Hermite form.
    g,log = field(p)
    n = p-1
    divs = [a for a in range(1,n+1) if n%a==0]
    pairs = [(log[x],log[(1-x)%p]) for x in range(2,p)]
    num = total = 0
    best = (Fraction(-1),)
    for a in divs:
        for d in divs:
            m = a*d
            step = a//gcd(a,n//d)
            for b in range(0,a,step):
                assert (n//d*b)%a==0
                # Reduce the second coordinate first. A missing key is an empty cell.
                h = Counter(((u-b*(v//d))%a,v%d) for u,v in pairs)
                val,c = extreme(h,m,p-2)
                t = n*n//m
                # Intersection with the axes and diagonal in log coordinates.
                r = n//a
                s = n//d*gcd(a,b)//a
                z = n//d*gcd(a,d-b)//a
                assert sum(v*v for v in h.values()) == p+t-r-s-z
                if p<=19:
                    H = {(u,v) for u in range(n) for v in range(n)
                         if v%d==0 and (u-b*(v//d))%a==0}
                    assert len(H)==t
                    assert (r,s,z)==tuple(sum(f(u,v) for u,v in H) for f in
                                         (lambda u,v:v==0,lambda u,v:u==0,lambda u,v:u==v))
                    assert all(h[((u-b*(v//d))%a,v%d)] ==
                               sum(((x-u)%n,(y-v)%n) in H for x,y in pairs)
                               for u,v in pairs)
                num += 1
                total += m
                best = max(best,(val,a,b,d,c))
    assert num == sum(gcd(a,n//d) for a in divs for d in divs)
    print("plane",p,"g",g,"groups",num,"cells",total,"maxQ a b d count",*best)


def rows_rref(s,r):
    # Unique reduced basis for each binary subspace of dimension r.
    for piv in combinations(range(s),r):
        free = [(i,j) for i,h in enumerate(piv) for j in range(h+1,s) if j not in piv]
        for bits in range(1<<len(free)):
            A = [1<<i for i in piv]
            for k,(i,j) in enumerate(free):
                if bits>>k & 1:
                    A[i] |= 1<<j
            yield tuple(A)


def encode(word,A):
    z = 0
    for i,r in enumerate(A):
        z |= ((word&r).bit_count()&1)<<i
    return z


def parity(p):
    g,log = field(p)
    s = 6
    tests = [(0,1,2,3,4,5),tuple(sorted({pow(g,i,p) for i in range(6)}))]
    profiles = [(A, tuple(encode(w,A) for w in range(1<<s)))
                for r in range(s+1) for A in rows_rref(s,r)]
    assert Counter(len(A) for A,_ in profiles)=={0:1,1:63,2:651,3:1395,4:651,5:63,6:1}
    for shifts in tests:
        assert len(shifts)==s
        words = Counter(sum((log[(x-a)%p]&1)<<i for i,a in enumerate(shifts))
                        for x in range(p) if x not in shifts)
        best = (Fraction(-1),)
        for A,map_ in profiles:
            h = Counter()
            for w,c in words.items():
                h[map_[w]] += c
            m = 1<<len(A)
            val,c = extreme(h,m,p-s)
            best = max(best,(val,len(A),A,c))
        print("parity",p,"shifts",*shifts,"spaces",len(profiles),
              "maxQ rank masks count",best[0],best[1],','.join(map(str,best[2])),best[3])


def mixed(p):
    g,log = field(p)
    n = p-1
    shifts = (0,1,2,3)
    pts = [tuple(log[(x-a)%p] for a in shifts) for x in range(4,p)]
    best = (Fraction(-1),)
    for t in range(n):
        v = (1,t,(t*t+1)%n,(t*t*t-1)%n)
        # The first coefficient makes the quotient surjective.
        h = Counter(sum(e*x for e,x in zip(v,row))%n for row in pts)
        val,c = extreme(h,n,p-4)
        best = max(best,(val,t,c))
    print("mixed",p,"g",g,"maps",n,"maxQ t count",*best)


def holdout():
    # Selected AFTER seeing (p,d)=(2521,30). All larger primes through 50000.
    # x,1-x in the d-th powers and x(1-x) in the 3d-th powers.
    # Work in field coordinates, independently of the logarithm-table search.
    tested = 0
    best = (Fraction(-1),)
    for p in range(2521,50001,6):
        if any(p%r == 0 for r in range(2,isqrt(p)+1)):
            continue
        n = p-1
        for d in range(1,isqrt(2*p//3)+1):
            m = 3*d*d
            if n%(6*d) or 2*m<p or m>2*p:
                continue
            j = n//d
            roots = [x for x in range(2,p)
                     if pow(x,j,p)==1 and pow(1-x,j,p)==1
                     and pow(x*(1-x),j//3,p)==1]
            S = set(roots)
            assert all((1-x)%p in S and pow(x,-1,p) in S for x in S)
            if p==2521:
                if d==30:
                    assert len(S)==14
                    print('discovery cell',p,d,*roots)
                continue
            tested += 1
            best = max(best, (discrepancy(len(S),m,p-2),p,d,len(S)))
    print('holdout zero cells',tested,'maxQ p d count',*best)


if __name__ == "__main__":
    for p in (5,7,11,13,17,19,29,31,41,61,97,101,193,241,421,1009,2521):
        all_planes(p)
    for p in (67,257,1009,4093,65537):
        parity(p)
    for p in (67,193,257,1009):
        mixed(p)
    holdout()
