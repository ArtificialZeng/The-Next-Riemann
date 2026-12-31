# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Independent integer checks. Run Python 3.11+ without -O. No external dependencies."""
from functools import cache
from itertools import permutations, product
from collections import Counter

assert __debug__


def valid(g):
    for i, row in enumerate(g):
        assert i not in row
        for j in row:
            assert i not in g[j]
            assert all(i not in g[k] for k in g[j])


def trace(g, order):
    assert sorted(order) == list(range(len(g)))
    prev, B, H = set(), 0, 0
    for t, v in enumerate(order):
        b = len(g[v] & prev)
        f = sum(v in g[x] for x in prev)
        nd = t - b - f
        B += b
        H += nd
        yield b, f, nd, B, H
        prev.add(v)


def blocks(a, b, c, d):
    # A,B,D transitive; C independent.
    parts = []
    for size in a, b, c, d:
        start = sum(map(len, parts))
        parts.append(list(range(start, start + size)))
    return [set(parts[(i+1) % 4]) | (set() if i == 2 else set(p[j+1:]))
            for i, p in enumerate(parts) for j in range(len(p))], parts


def missing(a, b, c, d):
    return a*c + b*d + c*(c-1)//2


@cache
def optimum(s, mode):
    # For any chosen last block, take its transitive maximum: among
    # possible last vertices this minimizes b and maximizes f without
    # changing the residual isomorphism type or the missing count.
    if not sum(s):
        return 0
    best = None
    for i, v in enumerate(s):
        if not v:
            continue
        b = s[(i+1) % 4]
        f = s[i-1] + (0 if i == 2 else v-1)
        nd = sum(s)-1-b-f
        if mode != 'free' and b > min(f, nd):
            continue
        t = optimum(s[:i]+(v-1,)+s[i+1:], mode)
        if t is not None and (best is None or b+t < best):
            best = t+b
    if mode == 'prefix' and best is not None and 2*best > missing(*s):
        return None
    return best


def family():
    s = 41, 3, 5, 4
    g, (A, B, C, D) = blocks(*s)
    valid(g)
    witness = D+A[:-1]+B+C+A[-1:]
    h = list(trace(g, witness))
    assert h[-1] == (3, 44, 5, 23, 227)
    assert all(3*b <= i and 2*t <= m for i,(b,f,d,t,m) in enumerate(h))
    assert all(b <= min(f,d) for b,f,d,t,m in trace(g,B+C+D+A))
    costs = [optimum(s,k) for k in ('free','balance','prefix')]
    assert costs[1] >= 114 and costs[2] is None
    print('53: final (b,f,nd,B,gamma)', h[-1], 'min free/balance/prefix', costs)
    failures = []
    for a,b,c,d in product(range(1,49), range(1,9), range(1,10), range(1,9)):
        z = a,b,c,d
        if optimum(z,'prefix') is None:
            failures.append((sum(z),z,optimum(z,'balance'),missing(*z)))
    print('27648 four-block tests; failures',len(failures),'first by order',min(failures))


def canonical(g):
    # Exact isomorphism key: degree pair is invariant. Try all tie orders.
    groups = {}
    for v,row in enumerate(g):
        key = len(row), sum(v in x for x in g)
        groups.setdefault(key,[]).append(v)
    def encode(parts):
        order = sum(parts,())
        return tuple(sum(1 << j for j,y in enumerate(order) if y in g[x]) for x in order)
    return min(encode(p) for p in product(*(permutations(groups[k]) for k in sorted(groups))))


def check(g):
    valid(g)
    n = len(g)
    out = [sum(1 << x for x in row) for row in g]
    inc = [sum(1 << i for i,r in enumerate(g) if x in r) for x in range(n)]
    def candidates(mask):
        for x in range(n):
            if mask >> x & 1:
                b = (mask & out[x]).bit_count()
                f = (mask & inc[x]).bit_count()
                if b <= min(f,mask.bit_count()-1-b-f):
                    yield x,b
    @cache
    def dp(mask):
        if not mask:
            return 0
        gamma = mask.bit_count()*(mask.bit_count()-1)//2 - sum(
            (mask & out[x]).bit_count() for x in range(n) if mask >> x & 1)
        best = min((b+dp(mask ^ (1 << x)) for x,b in candidates(mask)),default=n*n)
        return best if 2*best <= gamma else n*n
    mask = (1 << n)-1
    return bool(list(candidates(mask))), dp(mask) < n*n


def census():
    prev = [()]
    for n in range(1,7):
        reps = {}
        for g in prev:
            for word in product(range(3), repeat=n-1):
                # 1 = new to old, 2 = old to new.
                if any(word[i] == 1 and any(word[j] == 2 for j in row)
                       for i,row in enumerate(g)):
                    continue
                h = tuple(row | ({n-1} if word[i] == 2 else set()) for i,row in enumerate(g))
                h += ({i for i,w in enumerate(word) if w == 1},)
                reps.setdefault(canonical(h), h)
        prev = list(reps.values())
        cnt = Counter(map(check,prev))
        print('census',n,len(prev),sorted(cnt.items()))
        assert set(cnt) == {(True,True)}
    assert len(prev) == 6583


if __name__ == '__main__':
    family()
    census()


def cycle_certificate(a,b,c,d,inner):
    """Independent stronger count via packed cycles after the forced tail."""
    g, (A,B,C,D) = blocks(a,b,c,d)
    if inner:
        for i,v in enumerate(C):
            g[v].add(C[(i+1)%c])
    valid(g)
    assert c>d>b and c>=4
    assert all(len(g[x] & set(C)) == sum(x in g[z] for z in C) for x in C)
    h = list(trace(g,B+C+D+A))
    assert all(x<=min(y,z) for x,y,z,*_ in h)
    assert h[-1][3] == a*b+inner
    assert 2*(a*b+inner) > h[-1][4] == missing(a,b,c,d)-inner*c
    # Last non-A vertex is D; at most b A's remain. Any such k
    # A's work in this certificate since the cross arcs are complete.
    for k in range(b+1):
        used = set()
        for i in range(k):
            for j in range(b):
                cycle = [A[i],B[j],C[i],D[j],A[i]]
                for x,y in zip(cycle,cycle[1:]):
                    assert y in g[x] and (x,y) not in used
                    used.add((x,y))
        assert len(used)//4+(a-k)*b == a*b
    print('cycle packing', (a,b,c,d), 'inner cycle',inner,'balance min',a*b+inner,'gamma',h[-1][4])


if __name__ == '__main__':
    cycle_certificate(41,3,5,4,False)
    cycle_certificate(18,4,6,5,False)
    cycle_certificate(16,3,5,4,True)
