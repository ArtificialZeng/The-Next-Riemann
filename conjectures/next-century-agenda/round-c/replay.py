# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Python 3.11+. Integer-only. No random library, hash iteration decisions or solver."""
from itertools import product, permutations
assert __debug__
seed = 1000031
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


repsBy={}
def census():
    prev = [()]
    for n in range(1,7):
        reps = {}
        for g in prev:
            ins=[sum(i in r for r in g) for i in range(n-1)]
            need=[n-3*len(r)-d for r,d in zip(g,ins)]
            for word in product(range(3), repeat=n-1):
                # 1 = new to old, 2 = old to new.
                if any(word[i] == 1 and any(word[j] == 2 for j in row)
                       for i,row in enumerate(g)):
                    continue
                h = tuple(row | ({n-1} if word[i] == 2 else set()) for i,row in enumerate(g))
                h += ({i for i,w in enumerate(word) if w == 1},)
                reps.setdefault(canonical(h), h)
        prev = list(reps.values())
        print("types",n,len(prev))
        repsBy[n]=prev
    return prev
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
    row=stats.setdefault(tag,[0,0,0,0,0,0])
    row[0]+=1
    row[1]+=int(c>a)
    row[2]=max(row[2],n)
    row[3]=max(row[3],Fraction(2*c,h or 1))
    row[4]=max(row[4],c-a)
    if h>2*a: row[5]=max(row[5],Fraction(2*(c-a),h-2*a))
    return a,c

def sat(g):
    return all(i==j or j in r or i in s or any(j in g[k] for k in r)
               for i,r in enumerate(g) for j,s in enumerate(g))

def finish(rows,n):
    # Missing old ordered reachability must be repaired via the final vertex.
    full=(1<<(n-1))-1
    a=b=0
    for i,r in enumerate(rows):
        incoming=sum(1<<j for j,t in enumerate(rows) if t>>i&1)
        need=n-3*r.bit_count()-incoming.bit_count()
        if need>3: return
        if need>1: a|=1<<i
        miss=full&~(r|incoming|1<<i)
        for j,t in enumerate(rows):
            if r>>j&1: miss&=~t
        if miss: a|=1<<i; b|=miss
        if a&b: return
    rem=[i for i in range(n-1) if not (a|b)>>i&1]
    for w in product(range(3),repeat=len(rem)):
        x,y=a,b
        for i,d in zip(rem,w):
            if d==1:x|=1<<i
            if d==2:y|=1<<i
        if x and y and x.bit_count()+3*y.bit_count()>=n:
            if any(y>>i&1 and r&x for i,r in enumerate(rows)): continue
            g=[{j for j in range(n-1) if r>>j&1}|({n-1} if x>>i&1 else set())
               for i,r in enumerate(rows)]+[{j for j in range(n-1) if y>>j&1}]
            if dense(g) and strong(g) and sat(g): yield g

def census8():
    seen={}
    words=[(x,y) for x in range(64) for y in range(64)
           if not x&y and x.bit_count()+3*y.bit_count()>=5]
    for g in census():
        rows=[sum(1<<i for i in r) for r in g]
        need=[8-3*len(r)-sum(i in t for t in g) for i,r in enumerate(g)]
        if max(need)>6:continue
        must=sum(1<<i for i,d in enumerate(need) if d>4)
        touch=sum(1<<i for i,d in enumerate(need) if d>3)
        for x,y in words:
            if must&~x or touch&~(x|y): continue
            if any(y>>i&1 and r&x for i,r in enumerate(rows)): continue
            for h in finish([r|((x>>i&1)<<6) for i,r in enumerate(rows)]+[y],8):
                seen[canonical(h)]=h
    for key,g in sorted(seen.items()):
        print("order8",key,prime(g),record("census",g))
    print("types",8,len(seen))
    assert len(seen)==5 and sum(map(prime,seen.values()))==2
census8()
def census9():
    # Pivot at a minimum outdegree vertex. Classify its out-neighborhood O
    # and the rest R separately, then enumerate all legal rectangular links.
    seen={}
    for d in (2,3):
        r=8-d
        full=(1<<r)-1
        for base in repsBy[r]:
            a=[sum(1<<x for x in row) for row in base]
            b=[sum(1<<j for j,t in enumerate(a) if t>>i&1) for i in range(r)]
            # A missing R->I path cannot use O or the pivot as middle point.
            bad=0
            for i in range(r):
                miss=full&~(a[i]|b[i]|(1<<i))
                for j in base[i]:miss&=~a[j]
                bad|=miss
            for I in range(1,full):
                if I&bad or 3*d+I.bit_count()<9: continue
                M=full^I
                if M.bit_count()<d-1:continue
                if any(M>>i&1 and not a[i]&I for i in range(r)): continue
                # y: O->R, x: R->O. No O->I; exclude triangles with two R.
                links=[]
                y=M
                while y:
                    avail=full^y
                    for j in range(r):
                        if y>>j&1: avail&=~a[j]
                    x=avail
                    while True:
                        links.append((x,y))
                        if not x:break
                        x=(x-1)&avail
                    y=(y-1)&M
                for inside in repsBy[d]:
                    opts=[]
                    for j,row in enumerate(inside):
                        incoming=1+sum(j in s for s in inside)
                        opts.append([(x,y) for x,y in links
                                     if y.bit_count()+len(row)>=d and
                                     3*(y.bit_count()+len(row))+incoming+x.bit_count()>=9])
                    for L in product(*opts):
                        if any(L[j][1]&L[i][0] for i,row in enumerate(inside) for j in row):continue
                        if any(M>>i&1 and not any(y>>i&1 for x,y in L) for i in range(r)): continue
                        if any(len(base[i])+(I>>i&1)+sum(x>>i&1 for x,y in L)<d for i in range(r)):continue
                        g=[row|({8} if I>>i&1 else set())|{r+j for j,(x,y) in enumerate(L) if x>>i&1}
                           for i,row in enumerate(base)]
                        g.extend({r+s for s in row}|{i for i in range(r) if L[j][1]>>i&1}
                                 for j,row in enumerate(inside))
                        g.append(set(range(r,8)))
                        if not(dense(g) and strong(g) and sat(g)):continue
                        seen[canonical(g)]=g
    for key,g in sorted(seen.items()):
        print("order9",key,prime(g),record("census9",g))
    print("types",9,len(seen))
    assert len(seen)==49 and sum(map(prime,seen.values()))==26
census9()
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

def natural(g):
    a=h=0
    for i,r in enumerate(g):
        d=sum(x<i for x in r)
        h+=i-d-sum(i in g[x] for x in range(i))
        a+=d
        assert 3*d<=i and 2*a<=h
    return a

for n in range(9,17):
    seen=set()
    for _ in range(1200):
        g=circ(n,1+pick((n-1)//3))
        for i in range(pick(n)+1):
            v=pick(n)
            if g[v]: g[v].remove(sorted(g[v])[pick(len(g[v]))])
        saturate(g)
        key=tuple(map(frozenset,g))
        if key in seen or not (strong(g) and dense(g) and prime(g)): continue
        assert sat(g)
        seen.add(key)
        record("prime%d"%n,g)
        if len(seen)>=max(8,128>>(n-9)):break

for size in [(9,13,10,14),(11,17,12,18),(13,21,14,22),(16,27,17,28),(20,35,21,36)]:
    g=sub(circ(4),list(map(trans,size)))
    old=list(map(set,g))
    off=0
    for i,l in enumerate(size):
        for v in range(off,off+l-1):old[v].remove(v+1)
        off+=l
        if i%2:old[off-1].remove(off%len(g))
    assert prime(old) and dense(old) and strong(old)
    assert all(x<=y for x,y in zip(old,g)) and sat(g) and dense(g)
    print("complete",size,counts(circ(4),size))
for t in (1,2,3,6,11,21):
    g=sub(circ(4),list(map(trans,(t,4*t,2*t,5*t))))
    assert sat(g)
    q=(t+1)//2
    order=[*range(t,5*t-q),*range(5*t,12*t),*range(t),*range(5*t-q,5*t)]
    assert sorted(order)==list(range(12*t))
    ren={v:i for i,v in enumerate(order)}
    assert natural([{ren[y] for y in g[x]} for x in order])==4*t*t+t*q
    record("quadratic",g,(4*t*t,4*t*t+t*q))

for k in (2,3,4):
    n=3*k+1
    for j in range(25):
        size=[1]*n
        for _ in range(1+pick(min(6,16-n))):size[pick(n)]+=1
        g=sub(circ(n,k),list(map(trans,size)))
        assert sat(g)
        record("unequal%d"%n,g)

# Noncyclic groups Z_m x Z_2 and dihedral groups, with arbitrary generators.
for m in (4,6):
    for sign in (1,-1):
        def mul(x,y):
            return ((x%m+(sign if x>=m else 1)*(y%m))%m)+m*((x//m+y//m)%2)
        for S in combinations(range(1,2*m),2):
            g=[{mul(i,x) for x in S} for i in range(2*m)]
            if not strong(g):continue
            if any(x in g[y] or any(x in g[z] for z in g[y]) for x,r in enumerate(g) for y in r):continue
            record("abelian" if sign==1 else "dihedral",g)
            saturate(g)
            assert sat(g)
            record("cayley-complete",g)
# Q8 = signed {1,i,j,k}; encode sign as bit 2. i*j=k, j*k=i, k*i=j.
def quaternion(a,b):
    x,y=a%4,b%4
    flip=bool(x and y and (x==y or y%3+1==x))
    return (a^b)^(4*flip)
for gens in combinations([1,2,3,5,6,7],2):
    g=[{quaternion(a,b) for b in gens} for a in range(8)]
    if not strong(g): continue
    record("Q8",g)
    saturate(g)
    assert sat(g)
    record("Q8-complete",g)

# Damage small positive-gap examples and complete in different maximal orders.
for _ in range(100):
    g=sub(circ(4),list(map(trans,(1,4,2,5))))
    for j in range(1+pick(9)):
        v=pick(12)
        if g[v]: g[v].remove(sorted(g[v])[pick(len(g[v]))])
    saturate(g)
    assert sat(g)
    record("repair",g)
for k in (4,5,7,9,16,30,50,84,88):
    g=circ(3*k+1,k)
    g[-1].remove(0)
    g[0].add(len(g)-1)
    assert sat(g) and dense(g) and strong(g) and prime(g)
    # Original k-regular lower bound by last k vertices; one reversal loses at most one.
    a=k*(k+1)//2-1
    assert natural(g)==a
    record("prime-flip",g,(a,a))
for k in (1,2,3,4,5):
    g=sub(circ(4),[sub(circ(4),[circ(3*k+1,k)]*4)]*4)
    assert sat(g) and strong(g) and dense(g)
    # Each outer layer adds m^2 disjoint squares (m vertices per cell).
    u=k*(k+1)//2
    m=3*k+1
    for _ in range(2): u,m=4*u+m*m,4*m
    assert natural(g)==u
    record("mixed-towers",g,(u,u))
def cyclic_auto(g):
    # A circulant admits a single-cycle adjacency automorphism and conversely.
    n=len(g)
    def rec(path):
        if len(path)==n:
            nxt=path[1:]+[0]
            return all((path[j] in g[path[i]])==(nxt[j] in g[nxt[i]])
                       for i in range(n) for j in range(n))
        x=path[-1]
        for y in range(n):
            if y in path:continue
            if all((x in g[a])==(y in g[b]) and (a in g[x])==(b in g[y])
                   for a,b in zip(path,path[1:])):
                if rec(path+[y]):return True
        return False
    return rec([0])

# Torus Z4^2, and Dic_3: a^6=1, b^2=a^3, b a = a^-1 b.
torus=[{4*(i//4)+(i+1)%4,(i+4)%16} for i in range(16)]
dic=[{(i+1)%6,i+6} for i in range(6)]+[{6+(i-1)%6,(i+3)%6} for i in range(6)]
for label0,g in (("torus",torus),("dicyclic",dic)):
    assert strong(g) and not cyclic_auto(g)
    record(label0,g)
    saturate(g)
    assert sat(g)
    record(label0+"-completion",g)

# All transitive cell vectors in one 4-dimensional table. Every prefix
# optimum pays since it too is a state in the table (zero cells included).
def lattice():
    side=23
    dp=[0]*side**4
    stride=[side**i for i in (3,2,1,0)]
    count=gaps=0
    peaks=[0,0,0]
    args=[None]*3
    for j,s in enumerate(product(range(side),repeat=4)):
        if not j:continue
        t=sum(s)
        c=dp[j]=min(dp[j-stride[i]]+s[(i+1)%4] for i in range(4)
                    if s[i] and 3*s[(i+1)%4]<t)
        a=min(s[i-1]*s[i] for i in range(4))
        h=s[0]*s[2]+s[1]*s[3]
        assert a<=c and 2*c<=h
        if not min(s):continue
        count+=1
        gaps+=int(c>a)
        for i,v in enumerate([Fraction(2*c,h),c-a,Fraction(2*(c-a),h-2*a or 1)]):
            if v>peaks[i]:
                peaks[i]=v
                args[i]=(s,a,c,h)
    print("lattice extrema",args)
    stats["lattice"]=[count,gaps,4*(side-1),*peaks]
lattice()

def powered(k,sizes):
    from math import prod
    n=len(sizes)
    g=sub(circ(n,k),list(map(trans,sizes)))
    assert sat(g)
    strides=[prod(x+1 for x in sizes[i+1:]) for i in range(n)]
    total=prod(x+1 for x in sizes)
    a,c=[0]*total,[0]*total
    for j,s in enumerate(product(*(range(x+1) for x in sizes))):
        if not j:continue
        t=sum(s)
        u=v=t*t
        z=sum(s[1:k+1])
        h=t*(t-1)//2
        for i,x in enumerate(s):
            if x:
                h-=x*z+x*(x-1)//2
                u=min(u,z+a[j-strides[i]])
                if 3*z<t: v=min(v,z+c[j-strides[i]])
            z+=s[(i+k+1)%n]-s[(i+1)%n]
        assert u<=v and 2*v<=h
        a[j],c[j]=u,v
    record("weighted%d"%n,g,(a[-1],c[-1]))
for k in (2,3,4):
    n=3*k+1
    for j in range(1,n):
        s=[1]*n
        s[0]=[0,0,18,7,3][k]
        s[j]=[0,0,11,6,2][k]
        powered(k,s)
print("family runs positive-gap max-n peak-ratio peak-gap peak-gap/slack (positive slack only)")
for tag,row in sorted(stats.items()):print(tag,*row)
print("peaks",*(max(r[i] for r in stats.values()) for i in [3,4,5]))
