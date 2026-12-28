"""All margin-Q support checks for explicitly named matroids and labeled colorings."""
from itertools import combinations,product,permutations
from functools import lru_cache
from math import factorial
from fractions import Fraction as F

def rankmod(cols,r,p):
    a=[list(col) for col in cols];i=0
    for j in range(r):
        q=next((k for k in range(i,len(a)) if a[k][j]%p),None)
        if q is None:continue
        a[i],a[q]=a[q],a[i]; inv=pow(a[i][j],-1,p)
        a[i]=[(x*inv)%p for x in a[i]]
        for k in range(i+1,len(a)):
            c=a[k][j];a[k]=[(x-c*y)%p for x,y in zip(a[k],a[i])]
        i+=1
        if i==len(a):break
    return i

@lru_cache(None)
def patterns(k,r):
    rows=[a for a in product(range(r+1),repeat=k) if sum(a)==r]
    def go(rem,q):
        if len(q)==k:
            cols=tuple(zip(*q))
            if cols==tuple(sorted(cols)):yield cols
            return
        for a in rows:
            if all(x<=y for x,y in zip(a,rem)):yield from go(tuple(y-x for x,y in zip(a,rem)),q+[a])
    return tuple(go((r,)*k,[]))

def scan(r,k,cols,indep):
    n=r*k; masks=[((1<<r)-1)<<(i*r) for i in range(k)]
    bases=[];groups={}
    for s in combinations(range(n),r):
        ts=tuple(cols[i] for i in s)
        if len(set(ts))<r or not indep(ts):continue
        m=sum(1<<i for i in s);c=tuple((m&x).bit_count() for x in masks)
        bases.append(m);groups.setdefault(c,[]).append(m)
    count=0
    for Q in patterns(k,r):
        L=[groups.get(c,[]) for c in Q];L.sort(key=len)
        @lru_cache(None)
        def choose(i,mask):
            if i==k:return True
            return any(choose(i+1,mask|m) for m in L[i] if not mask&m)
        assert choose(0,0),(r,k,Q)
        count+=1
    # Count all ordered partitions from the same occurrence matroid.
    # When counting arbitrary bases, distinguish by smallest remaining label
    # then multiply by k!, avoiding repeated output row permutations.
    ALL=(1<<n)-1
    byfirst=[[] for _ in range(n)]
    for m in bases:
        for j in range(n):
            if m>>j&1:byfirst[j].append(m)
    @lru_cache(None)
    def partition(mask):
        if mask==0:return 1
        j=(mask&-mask).bit_length()-1
        return sum(partition(mask^m) for m in byfirst[j] if m&mask==m)
    total=partition(ALL)*factorial(k)
    rainbow=None
    if k==r:
        R=groups.get((1,)*k,[])
        by=[[] for _ in range(n)]
        for m in R:
            for j in range(n):
                if m>>j&1:by[j].append(m)
        @lru_cache(None)
        def rpc(mask):
            if not mask:return 1
            j=(mask&-mask).bit_length()-1
            return sum(rpc(mask^m) for m in by[j] if m&mask==m)
        rainbow=rpc(ALL)*factorial(k)
        assert rainbow>0;count+=1
    assert total>0;count+=1
    return count,total,rainbow

def run(verbose=False):
    count=0
    families=[]
    # Underlying base ground sets (0..m-1); use deterministic max-uncovered
    # greedy source rows then lex order. Multiple occurrences are parallel.
    for r in (2,3,4):
        families.append((f'U{r}',r,r*r,lambda s:True))
    for r in (2,3,4):
        families.append((f'parallel{r}',r,r,lambda s:True)) # repetitions induce parallel copies
    for nodes in (4,5):
        ec=list(combinations(range(nodes),2));r=nodes-1
        def g(s,ec=ec,r=r):
            vs=[]
            for i in s:
                a,b=ec[i]
                vs.append(tuple(int(j in (a,b)) for j in range(r)))
            return rankmod(vs,r,2)==r
        families.append((f'graphic-K{nodes}',r,len(ec),g))
    vec=[tuple((i>>j)&1 for j in range(3)) for i in range(1,8)]
    for p,name in ((2,'Fano'),(3,'non-Fano')):
        families.append((name,3,7,lambda s,p=p:rankmod([vec[i] for i in s],3,p)==3))
    bad={frozenset((2*a,2*a+1,2*b,2*b+1))for a,b in combinations(range(4),2) if (a,b)!=(2,3)}
    families.append(('Vamos',4,8,lambda s:frozenset(s) not in bad))
    v4=[tuple(int(i==j) for j in range(4))for i in range(4)]
    v4+= [tuple(1-x for x in v)for v in v4]
    families.append(('binary-spike4',4,8,lambda s:rankmod([v4[i]for i in s],4,2)==4))
    sets=(1,3,5,2,6,7,4,5,7)
    families.append(('transversal3',3,9,lambda s:any(all(sets[i]>>j&1 for i,j in zip(s,P)) for P in permutations(range(3)))))
    bad9={frozenset((i,3+j,6+(i+j)%3))for i,j in product(range(3),repeat=2)}
    families.append(('sparse-paving3',3,9,lambda s:frozenset(s) not in bad9))
    for name,r,m,indep in families:
        base=[b for b in combinations(range(m),r) if indep(b)]
        for k in sorted({2,3,r}):
            if k*r>16:continue
            uncovered=set(range(m));rows=[]
            for i in range(k):
                B=min(base,key=lambda b:(-len(set(b)&uncovered),b))
                rows.append(B);uncovered-=set(B)
            cols=tuple(x for b in rows for x in b)
            c,N,R=scan(r,k,cols,indep);count+=c
            if verbose:print(name,r,k,rows,'Q classes',len(patterns(k,r)),'N',N,'R',R,flush=True)
    return count
if __name__=='__main__':print('named checks',run(True))
