# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Python 3.11+. Integer-only. No random library, hash iteration decisions or solver."""
from functools import cache
from itertools import product, permutations
from collections import Counter
assert __debug__
seed = 980031
def pick(n):
    global seed
    seed = (seed*6364136223846793005 + 1442695040888963407) % (1<<64)
    return (seed>>17)%n

def check(g):
    for x,row in enumerate(g):
        assert x not in row
        for y in row:
            assert x not in g[y] and not g[y] & {i for i,z in enumerate(g) if x in z}

def solve(g):
    # Compare minimum B for unrestricted, final CHC, every-step CHC,
    # and full prefix law (infeasible = inf). Exact last-vertex DP.
    check(g)
    n = len(g)
    out = [sum(1<<x for x in row) for row in g]
    size = 1<<n
    inf = n*n+1
    free, step, good = [[0]*size for _ in range(3)]
    for s in range(1,size):
        t = s.bit_count()-1
        holes = t*(t+1)//2
        a = z = c = p = inf
        r = s
        while r:
            x = r & -r
            r ^= x
            d = (s & out[x.bit_length()-1]).bit_count()
            holes -= d
            j = s^x
            a = min(a,free[j]+d)
            if 3*d<=t:
                z = min(z,free[j]+d)
                c = min(c,step[j]+d)
                p = min(p,good[j]+d)
        free[s],step[s],good[s] = a,c,p if 2*p<=holes else inf
        assert a<=z<=c<=good[s]
        assert 2*good[s]<=holes, ("induced failure",g,s,a,z,c,p,holes)
        assert c==good[s], ("step optimum gap",g,s,c,good[s])
    assert 2*good[-1]<=holes,(g,a,z,c,p,holes)
    return a<z,z<c,c<good[-1],2*good[-1]==holes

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
        cnt = Counter(map(solve,prev))
        print('census',n,len(prev),sorted(cnt.items()))
        assert len(prev)==[0,1,2,6,32,317,6583][n]
    assert len(prev) == 6583


def circ(n,k=1):
    assert n>3*k
    return [{(i+x)%n for x in range(1,k+1)} for i in range(n)]

def sub(base,blocks):
    start = [sum(map(len,blocks[:i])) for i in range(len(base))]
    return [{start[i]+x for x in row} |
            {start[j]+y for j in base[i] for y in range(len(blocks[j]))}
            for i,block in enumerate(blocks) for row in block]

def saturate(g):
    n=len(g)
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    while pairs:
        i,j=pairs.pop(pick(len(pairs)))
        if i not in g[j] and not any(i in g[z] for z in g[j]):
            g[i].add(j)
    return g

def probes():
    for n in range(7,15):
        hist=Counter()
        for i in range(240 if n<=11 else 64):
            if i%4==0:
                g=circ(n,(n-1)//3)
            elif i%4==1:
                g=[set() for _ in range(n)]
            else:
                k=4 if i%4==2 else 7
                s=[1]*k
                for _ in range(n-k):s[pick(k)]+=1
                g=sub(circ(k,k//3),[circ(m,(m-1)//3) for m in s])
            for _ in range(pick(n+1)):
                x=pick(n)
                if g[x]:g[x].remove(sorted(g[x])[pick(len(g[x]))])
            if i%3: saturate(g)
            hist[solve(g)]+=1
        print('general',n, sorted(hist.items()))

def sizesweep(k,span):
    m=(k-1)//3
    @cache
    def dp(s):
        if not sum(s): return 0
        h=sum(s)
        diag=sum(s[i]*sum((s+s)[i+m+1:i+k-m]) for i in range(k))//2
        best=h*h+1
        for i,v in enumerate(s):
            d=sum((s+s)[i+1:i+m+1])
            if v and 3*d<h:
                c=dp(s[:i]+(v-1,)+s[i+1:])
                if c is not None:best=min(best,d+c)
        if 2*best<=diag:return best
        return None
    for s in product(range(1,span+1),repeat=k):
        assert dp(s) is not None,s
    print('transitive',k,span**k)
    dp.cache_clear()


def works(g,order):
    assert sorted(order)==list(range(len(g)))
    B=M=0
    for i,v in enumerate(order):
        b=sum(x in g[v] for x in order[:i])
        B+=b
        M+=i-b-sum(v in g[x] for x in order[:i])
        if 3*b>i or 2*B>M:return False
    return True

def certify(g,want=False):
    check(g)
    n=len(g)
    out=[sum(1<<x for x in row) for row in g]
    inc=[sum(1<<x for x in range(n) if i in g[x]) for i in range(n)]
    for start in range(n):
        seq=list(range(start,n))+list(range(start))
        if works(g,seq):return seq if want else False
    for trial in range(80):
        rem=(1<<n)-1
        p=[]
        while rem:
            t=rem.bit_count()-1
            candidates=[]
            for i in range(n):
                if rem>>i&1:
                    d=(out[i]&rem).bit_count()
                    if 3*d>t:continue
                    f=(inc[i]&rem).bit_count()
                    score=[d*100-f,3*d+f,2*d-f,d-f,3*d-f,d*100+f][trial%6]
                    candidates.append((score,((i+trial)*2654435761)%2147483647,i))
            if not candidates:break
            v=min(candidates)[2]
            rem^=1<<v
            p.append(v)
        if not rem and works(g,p[::-1]):return p[::-1] if want else trial>0
    # Repair a near-circular order by delaying ineligible choices.
    for start in range(n):
        for direction in (1,-1):
            rem=(1<<n)-1
            p=[]
            pref=[(start-i*direction)%n for i in range(n)]
            for t in range(n-1,-1,-1):
                v=next((i for i in pref if rem>>i&1 and 3*(out[i]&rem).bit_count()<=t),None)
                if v is None:break
                rem^=1<<v
                p.append(v)
            if not rem and works(g,p[::-1]):return p[::-1] if want else True
    # Try four consecutive cells on recalcitrant orders, without assuming
    # that perturbations respect the cells. Recheck all actual arcs.
    if n>=24:
        cells=[]
        for j in range(4):
            a=(n*j+3)//4
            z=(n*(j+1)+3)//4
            seq=certify([{y-a for y in g[i] if a<=y<z} for i in range(a,z)],True)
            cells.append([a+y for y in seq])
        for p in permutations(cells):
            path=sum(p,[])
            if works(g,path):return path if want else True
    # A failed state is cached only after exhausting every eligible last
    # vertex under the inherited upper bound. A larger budget must be retried.
    forbidden={}
    def go(s,M,budget):
        if not s:return []
        budget=min(budget,M//2)
        if budget<=forbidden.get(s,-1):return None
        t=s.bit_count()-1
        cand=[]
        for i in range(n):
            if s>>i&1:
                d=(s&out[i]).bit_count()
                f=(s&inc[i]).bit_count()
                if 3*d<=t and d<=budget:
                    cand.append((d,-f,i))
        for d,nf,i in sorted(cand):
            p=go(s^(1<<i),M-t+d-nf,budget-d)
            if p is not None:return p+[i]
        forbidden[s]=budget
        return None
    M=n*(n-1)//2-sum(map(len,g))
    # Keep low cost histories going backwards. M is the holes remaining,
    # so never accept unless *all* prefix budgets are checked afterwards.
    for width in (20,150):
        pool={(1<<n)-1:(0,[],M)}
        for t in range(n-1,-1,-1):
            nxt={}
            for s,(spent,path,left) in pool.items():
                for i in range(n):
                    if not s>>i&1:continue
                    d=(out[i]&s).bit_count()
                    if 3*d>t or (spent+d)*2>M:continue
                    j=s^(1<<i)
                    f=(inc[i]&s).bit_count()
                    entry=(spent+d,path+[i],left-(t-d-f))
                    if j not in nxt or entry<nxt[j]:nxt[j]=entry
            pool=dict(sorted(nxt.items(), key=lambda a:(2*a[1][0]+a[1][2],a[1]))[:width])
        if 0 in pool and works(g,pool[0][1][::-1]):return pool[0][1][::-1] if want else True
    print("exact fallback",n,flush=True)
    order=go((1<<n)-1,M,M//2)
    assert order is not None, g
    assert works(g,order)
    return order if want else len(forbidden)>0

def cell(n,i):
    if i==0:return [set(range(x+1,n)) for x in range(n)]
    if i==1:return [set() for _ in range(n)]
    if i==2:return circ(n,(n-1)//3)
    if i==3 and n>=4:
        q=[1]*4
        for _ in range(n-4):q[pick(4)]+=1
        return sub(circ(4),[cell(x,pick(3)) for x in q])
    return saturate([set() for _ in range(n)])

def whole(base,blocks,g):
    # Sufficient witness using complete cells. Acyclic or circulant cells
    # usually work as-is; otherwise find their own ordering first.
    orders=[]
    for c in blocks:
        order=list(range(len(c)))
        if not works(c,order):
            order=certify(c,True)
        orders.append(order)
    sizes=list(map(len,blocks))
    start=[sum(sizes[:i]) for i in range(len(base))]
    @cache
    def visit(mask):
        if not mask:return []
        for i in range(len(base)):
            if not mask>>i&1:continue
            row=sum(sizes[j] for j in base[i] if mask>>j&1)
            t=sum(sizes[j] for j in range(len(base)) if j!=i and mask>>j&1)
            if 3*row>t:continue
            # Cross terms at this cell boundary, independent of the path.
            B=H=0
            for j in range(len(base)):
                if mask>>j&1:
                    H+=sizes[j]*sum(sizes[z] for z in range(j) if mask>>z&1
                        and z not in base[j] and j not in base[z])
            submask=mask^(1<<i)
            p=visit(submask)
            if p is None:continue
            B=sum(sizes[j]*sizes[z] for idx,j in enumerate(p+[i]) for z in p[:idx] if z in base[j])
            if 2*B<=H:return p+[i]
        return None
    for i in range(len(base)):
        p=list(range(i,len(base)))+list(range(i))
        seq=[start[j]+x for j in p for x in orders[j]]
        if works(g,seq):return True
    p=visit((1<<len(base))-1)
    return p is not None and works(g,[start[j]+x for j in p for x in orders[j]])

def mixed():
    for k in (4,5,6,7,10):
        graph=circ(k,(k-1)//3)
        backtrack=big=0
        for i in range(360):
            sizes=[1+pick(10) for _ in range(k)]
            if i%8==0:sizes[pick(k)]=60
            if i%8==1:sizes=[4]*k
            blocks=[cell(n,pick(5)) for n in sizes]
            g=sub(graph,blocks)
            check(g)
            big=max(big,len(g))
            if not whole(graph,blocks,g):
                backtrack+=1
                certify(g)
        print('mixed',k,360,'max n',big,'vertex search',backtrack)

def rotation():
    for s in product(range(1,19),repeat=4):
        for i in range(4):
            a,b,c,d=s[i:]+s[:i]
            if 2*b<=c+d and 2*a*b<=a*c+b*d:break
        else:raise AssertionError(s)
    print('C4 rotation certificates',18**4)

def glued():
    hist=Counter()
    for n in (8,9,10,11,12,13,14):
        for i in range(36):
            # Two tight squares, or a square and a seven-vertex circulant.
            k=7 if n>=11 and i%2 else 4
            g=circ(4)+[{x+4 for x in row} for row in circ(k,k//3)]
            g.extend(set() for _ in range(n-len(g)))
            g=saturate(g)
            hist[solve(g)]+=1
    print('glued DP',sorted(hist.items()))
    for n in (16,25,31,40,61):
        cnt=0
        for i in range(40):
            g=circ(n,(n-1)//3) if i%2 else sub(circ(4),[cell(n//4+(j<n%4),3) for j in range(4)])
            for _ in range(n):
                v=pick(n)
                if g[v]:g[v].remove(sorted(g[v])[pick(len(g[v]))])
            if i%3:g=saturate(g)
            cnt+=certify(g)
        print('perturbed',n,40,'needed a greedy retry or search',cnt)

def intermediate():
    # Test a terminal-feasible ordering, not just a graph optimum.
    bad=0
    for g in ([{4,1},{4,2},{3},{0},{2},set()],circ(7,2)):
        check(g)
        n=len(g)
        H=n*(n-1)//2-sum(map(len,g))
        for p in permutations(range(n)):
            costs=[sum(x in g[v] for x in p[:i]) for i,v in enumerate(p)]
            if all(3*c<=i for i,c in enumerate(costs)) and 2*sum(costs)<=H and not works(g,p):
                bad+=1
        solve(g)
    assert bad
    print('terminal passing orders with an intermediate failure',bad)

if __name__=='__main__':
    for k,m in [(4,14),(5,6),(6,5),(7,4),(10,2)]:sizesweep(k,m)
    census()
    probes()
    rotation()
    intermediate()
    mixed()
    glued()

    for sink in (False,True):
        g=sub(circ(4),[cell(n,0) for n in [1,4,2,5]])
        if sink:
            for r in g:r.add(12)
            g.append(set())
        gaps=solve(g)
        assert gaps==(not sink,sink,False,False)
        print('forced optimum gap, sink',sink,gaps)
    # All pairs of deletions (including one deletion) around tight circulants.
    for n in (7,10):
        base=circ(n,n//3)
        arcs=[(x,y) for x,row in enumerate(base) for y in sorted(row)]
        hist=Counter()
        for i,e in enumerate(arcs):
            for f in arcs[i:]:
                g=[row.copy() for row in base]
                for x,y in [e,f]:g[x].discard(y)
                hist[solve(g)]+=1
        print('deletion DP',n,sorted(hist.items()))
