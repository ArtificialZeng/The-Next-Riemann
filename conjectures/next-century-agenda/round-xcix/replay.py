# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Python 3.11+. Integer-only. No random library, hash iteration decisions or solver."""
from functools import cache
from itertools import product, permutations
assert __debug__
seed = 990031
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
    return a,c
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
    for n in range(1,8):
        reps = {}
        for g in prev:
            ins=[sum(i in r for r in g) for i in range(n-1)]
            need=[n-3*len(r)-d for r,d in zip(g,ins)]
            if n==7 and max(need)>3: continue
            for word in product(range(3), repeat=n-1):
                if n==7 and (3*word.count(1)+word.count(2)<7 or any(a>(0,1,3)[b] for a,b in zip(need,word))): continue
                # 1 = new to old, 2 = old to new.
                if any(word[i] == 1 and any(word[j] == 2 for j in row)
                       for i,row in enumerate(g)):
                    continue
                h = tuple(row | ({n-1} if word[i] == 2 else set()) for i,row in enumerate(g))
                h += ({i for i,w in enumerate(word) if w == 1},)
                if n==7 and not strong(h): continue
                reps.setdefault(canonical(h), h)
        prev = list(reps.values())
        print("types",n,len(prev))
    for g in prev: record("census",g)
    return len(prev)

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

from fractions import Fraction
from itertools import combinations

def strong(g):
    for h in (g,[{i for i,r in enumerate(g) if j in r} for j in range(len(g))]):
        s={0}
        while (t:=s.union(*(h[i] for i in s)))!=s: s=t
        if len(s)!=len(g): return False
    return True

def prime(g):
    # Close each pair under external distinguishers.
    n=len(g)
    out=[sum(1<<i for i in row) for row in g]
    inc=[sum(1<<i for i,r in enumerate(g) if j in r) for j in range(n)]
    for i,j in combinations(range(n),2):
        seen=1<<i
        q=1<<j
        while q:
            bit=q&-q
            v=bit.bit_length()-1
            seen|=bit
            q=(q|(out[i]^out[v])|(inc[i]^inc[v]))&~seen
        if seen.bit_count()<n: return False
    return True

def dense(g):
    return all(3*len(r)+sum(i in t for t in g)>=len(g) for i,r in enumerate(g))

stats={}
def record(tag,g,exact=None):
    check(g)
    n=len(g)
    a,c=solve(g) if exact is None else exact
    h=n*(n-1)//2-sum(map(len,g))
    assert 0<=2*a<=2*c<=h,(tag,g,a,c,h)
    row=stats.setdefault(tag,[0,0,0,0,0])
    row[0]+=1
    row[1]+=int(c>a)
    row[2]=max(row[2],n)
    row[3]=max(row[3],Fraction(2*c,h or 1))
    row[4]=max(row[4],c-a)
    return a,c

assert census()==1
def targeted():
    for n in range(8,17):
        found=set()
        for _ in range(3000):
            g=circ(n,1+pick((n-1)//3))
            for i in range(pick(n)):
                v=pick(n)
                if len(g[v])>1: g[v].remove(sorted(g[v])[pick(len(g[v]))])
            saturate(g)
            key=tuple(map(frozenset,g))
            if key not in found and dense(g) and strong(g) and prime(g):
                found.add(key)
                record("prime-%d"%n,g)
                if len(found)>=max(6,1600>>(n-6)): break
        print(n,len(found))
targeted()
def trans(n):
    return [set(range(i+1,n)) for i in range(n)]

def counts(base,sizes):
    # Internal transitive orders can be sorted in place. Backward external
    # counts unchanged, internal ones vanish. C4 beta by transversal averaging.
    from math import prod
    stride=[prod(x+1 for x in sizes[i+1:]) for i in range(len(base))]
    N=prod(x+1 for x in sizes)
    dp=[0]*N
    for j,s in enumerate(product(*(range(x+1) for x in sizes))):
        if not j: continue
        t=sum(s)
        dp[j]=min(dp[j-stride[i]]+s[(i+1)%4] for i in range(4)
                  if s[i] and 3*s[(i+1)%4]<t)
    g=sub(base,list(map(trans,sizes)))
    a=min(sizes[i-1]*sizes[i] for i in range(4))
    return record("filtered-scale" if dense(g) else "scale",g,(a,dp[-1]))

for sizes in [(1,4,2,5),(14,56,28,70),(5,9,6,10),(25,45,30,50),(16,30,17,31)]:
    assert strong(sub(circ(4),list(map(trans,sizes))))
    print("sizes",sizes,counts(circ(4),sizes))

def natural(g):
    a=h=0
    for i,r in enumerate(g):
        d=sum(x<i for x in r)
        h+=i-d-sum(i in g[x] for x in range(i))
        a+=d
        assert 3*d<=i and 2*a<=h
    return a

for k in range(4,55):
    n=3*k+1
    g=circ(n,k)
    for j in range(1,k//2+1):
        g[n-j].remove(0)
        # Regular before deletion: final k vertices cost at least k+...+1.
        a=k*(k+1)//2-j
        assert strong(g)
        if j in (1,k//2): assert natural(g)==a and dense(g)
        if j in (1,k//2):
            record("prime-deletion" if prime(g) else "deletion",g,(a,a))

for m,k in [(5,1),(6,1),(7,2),(8,2),(10,3),(13,4)]:
    for t in range(20):
        cells=[trans(1) for i in range(m)]
        if m<=10 and t%3==0: cells[pick(m)]=circ(4)
        while sum(map(len,cells))<min(15,10+t%6+m//4):
            i=pick(m)
            if len(cells[i])<4:
                l=len(cells[i])+1
                cells[i]=trans(l) if pick(2) else [set() for _ in range(l)]
        record("mixed-%d"%m,sub(circ(m,k),cells))
# Dense forward joins of tight towers, each tight tower contributes 20.
# Each 4-product has n^2 disjoint cross cycles by the Latin grid.
tower=sub(circ(4),[circ(4)]*4)
for copies in range(2,12):
    g=sub(trans(copies),[tower]*copies)
    assert natural(g)==20*copies
    record("tower-network",g,(20*copies,20*copies))
# Arbitrary-size internals as loose tests, explicitly NOT optima.
for m,k in [(5,1),(6,1),(7,2),(8,2),(10,3),(13,4)]:
    for j in range(40):
        # equal outer cell sizes allow any independently paid inner orders
        cells=[(tower,trans(16),[set() for _ in range(16)],circ(16,5))[pick(4)] for _ in range(m)]
        g=sub(circ(m,k),cells)
        check(g)
        natural(g)
        for _ in range(12):
            i=pick(len(g))
            if g[i]: g[i].remove(sorted(g[i])[pick(len(g[i]))])
        natural(g)
print("large mixed witnesses",480,"max order",208)
def engineered(sizes):
    # Delete adjacent internal arcs (path complement) and a B->C and D->A link.
    a,b,c,d=sizes
    g=sub(circ(4),list(map(trans,sizes)))
    base=0
    for n in sizes:
        for x in range(base,base+n-1): g[x].remove(x+1)
        base+=n
    g[a+b-1].remove(a+b)
    g[-1].remove(0)
    assert prime(g) and strong(g) and dense(g)
    # Relax internal arcs entirely. State remembers both special sources;
    # assume the special targets are present whenever their cells are nonempty
    # (optimistic discount, even without tracking their identities).
    @cache
    def dp(x,y,z,w,p,q):
        if x+y+z+w==0: return 0,0
        best=step=10**6
        for count,cost,key in (
            (x,y,(x-1,y,z,w,p,q)),(y-p,z,(x,y-1,z,w,p,q)),
            (p,max(0,z-1),(x,y-1,z,w,0,q)),(z,w,(x,y,z-1,w,p,q)),
            (w-q,x,(x,y,z,w-1,p,q)),(q,max(0,x-1),(x,y,z,w-1,p,0))):
            if count:
                u,v=dp(*key)
                best=min(best,u+cost)
                if 3*cost<x+y+z+w: step=min(step,v+cost)
        return best,step
    lo=dp(a,b,c,d,1,1)
    dp.cache_clear()
    # Feasible upper bound: peel inside each cell in reverse natural order.
    @cache
    def ub(x,y,z,w):
        if x+y+z+w==0: return 0,0
        best=step=10**6
        for i,r in enumerate((x,y,z,w)):
            if not r: continue
            nxt=[x,y,z,w]
            cost=nxt[(i+1)%4]
            if i in (1,3) and r==sizes[i] and cost: cost-=1
            nxt[i]-=1
            u,v=ub(*nxt)
            best=min(best,u+cost)
            if 3*cost<x+y+z+w: step=min(step,v+cost)
        holes=x*z+y*w+sum(max(0,r-1) for r in (x,y,z,w))+int(y==b and z>0)+int(w==d and x>0)
        if 2*step>holes: step=10**6
        return best,step
    hi=ub(*sizes)
    ub.cache_clear()
    print("engineered",sizes,lo,hi)
    assert lo==hi
    record("engineered-prime",g,lo)
for sizes in [(9,13,10,14),(11,17,12,18),(13,21,14,22),(16,27,17,28),(20,35,21,36)]:
    engineered(sizes)
print("family count positive-gap max-order peak-ratio peak-gap")
for tag,row in sorted(stats.items()): print(tag,*row)
print("peaks",max(r[3] for r in stats.values()),max(r[4] for r in stats.values()))
