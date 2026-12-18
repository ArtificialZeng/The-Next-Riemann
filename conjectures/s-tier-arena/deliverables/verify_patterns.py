"""Exact checks for local-pattern-counting.md. Python 3.10+, no dependencies."""
from itertools import combinations, product
from collections import defaultdict
from fractions import Fraction


def enumerate_walks(p, S, k):
    N = C = 0
    for seq in product(S, repeat=2*k):
        x = seq[::2]
        y = seq[1::2]
        a = b = 1
        for i in range(k):
            a = a * (x[i] - y[i]) % p
            b = b * (x[(i+1) % k] - y[i]) % p
        if a and b:
            N += 1
            C += (a == b)
    return N, C


def convolution(p, S, k):
    # Row pairs carry the ratios (x-y)/(u-y) in the multiplicative group.
    # Counts at each step are computed in its integral group algebra.
    ratios = {}
    for x in S:
        for u in S:
            z = defaultdict(int)
            for y in S:
                if y not in (x,u):
                    z[(x-y)*pow(u-y, -1, p) % p] += 1
            ratios[x,u] = z
    trace = [0]*p
    for x in S:
        row = {(x,1):1}
        for _ in range(k):
            new = defaultdict(int)
            for (v,a), weight in row.items():
                for u in S:
                    for b, m in ratios[v,u].items():
                        new[u,a*b % p] += weight*m
            row = new
        for (u,a), weight in row.items():
            if u == x:
                trace[a] += weight
    return trace


def walk_tests():
    for p,k in [(5,2),(7,2),(11,3),(13,3)]:
        count = direct = 0
        peak = Fraction()
        # Representatives up to translation, allowing repetitions of orbits.
        for n in range(2,p+1):
            for rest in combinations(range(1,p), n-1):
                S = (0,)+rest
                t = convolution(p, S, k)
                N = (n-1)**(2*k) + (n-1)
                assert sum(t) == N
                assert all(t[1] >= t[a] == t[pow(a,-1,p)] for a in range(1,p))
                D = (p-1)*t[1]-N
                assert D >= 0
                if p<=7 or n<=3:
                    assert enumerate_walks(p,S,k) == (N, t[1])
                    direct += 1
                if n==p:
                    assert D == (p-2)*(p-1)*p**k
                peak = max(peak, Fraction(D,n**k))
                count += 1
        print('p',p,'k',k,'subsets with 0',count,'direct',direct,'max D/n^k',peak)


def factor_tests():
    # Verify the exact identity behind (5) on all subgraphs of a fixed K4
    # with different bilinear rules, including a constant exceptional row.
    edges = list(combinations(range(4),2))
    rules = [(0,1,-1,0),(1,0,0,1),(1,1,0,1),(1,0,2,1),(0,2,1,1),(1,1,1,2)]
    for p in (5,7,11,13):
        signs = {t*t % p for t in range(1,p)}
        lists = [tuple(a for a in range(p) if (a+i)%4 != 1) for i in range(4)]
        def ok(t,w):
            i,j = edges[t]
            a,b,c,d = rules[t]
            assert (a*d-b*c)%p
            x,y = w[i],w[j]
            z = (a*x*y+b*x+c*y+d) % p
            if (a*x+c)%p:
                r = -(b*x+d)*pow(a*x+c,-1,p) % p
                assert z == (a*x+c)*(y-r)%p
            return z != 0 and (z in signs) == (t%2 == 0)
        # Tabulate all restricted instances by direct enumeration.
        def full(V,F):
            pairs = [(i,lists[i]) for i in V]
            return sum(all(ok(t,w) for t in F)
                       for z in product(*(A for _,A in pairs))
                       for w in [dict(zip(V,z))])
        V = tuple(range(4))
        tab = {}
        for rm in [-1,0,1,2,3]:
            v = tuple(i for i in V if i!=rm)
            avail = [t for t,e in enumerate(edges) if rm not in e]
            for mask in range(1<<len(avail)):
                F = frozenset(t for h,t in enumerate(avail) if (mask>>h)&1)
                tab[rm,F] = full(v, F)
        count = 0
        for mask in range(64):
            F = frozenset(t for t in range(6) if (mask>>t)&1)
            for t in F:
                i,j = edges[t]
                E = [frozenset(a for a in F if u not in edges[a]) for u in (i,j)]
                J = tuple(v for v in V if v not in (i,j))
                totals = [0]*4
                for z in product(*(lists[v] for v in J)):
                    w = dict(zip(J,z))
                    if not all(ok(a,w) for a in E[0] & E[1]):
                        continue
                    A = [x for x in lists[i] if all(ok(a,{**w,i:x}) for a in E[1]-E[0])]
                    B = [y for y in lists[j] if all(ok(a,{**w,j:y}) for a in E[0]-E[1])]
                    block = [len(A),len(B),len(A)*len(B),
                             sum(ok(t,{i:x,j:y}) for x,y in product(A,B))]
                    totals = [x+y for x,y in zip(totals,block)]
                assert totals == [tab[j,E[1]],tab[i,E[0]],tab[-1,F-{t}],tab[-1,F]]
                count += 1
        print('p',p,'edge decompositions',count)


def star_tests():
    for p in (101,257,1009,4093):
        Q = {a*a % p for a in range(1,p)}
        assert len(Q)==(p-1)//2
        n = p//6
        A = sorted(Q)[:n]
        deg = [sum((y-x)%p in Q for y in A) for x in range(n)]
        d = (n-1).bit_length()*2
        moments = [sum(v**j for v in deg) for j in range(d+1)]
        assert all(b*b<=a*c for a,b,c in zip(moments,moments[1:],moments[2:]))
        # In the graph with one edge missing its leaf still has n choices.
        last = Fraction(2*moments[-1], n*moments[-2])
        assert last <= 2 and last**d >= Fraction(2**d,n)
        print('star p',p,'n',n,'degree',d,'last ratio >',int(1000*last-1),'/1000')


if __name__ == "__main__":
    factor_tests()
    star_tests()
    walk_tests()
