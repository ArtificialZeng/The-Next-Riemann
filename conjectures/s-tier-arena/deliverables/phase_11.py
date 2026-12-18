"""Exact tests for the phase and cut obstruction. Python 3.10+, no dependencies."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
from fractions import Fraction

def subs(mask):
    x=mask
    while True:
        yield x
        if not x:break
        x=(x-1)&mask

def forest(S,A,B):
    # Parallel edges count as cycles. The tags keep vertex sets disjoint.
    parent={}
    def root(z):
        while z in parent:z=parent[z]
        return z
    for x in S:
        u=root((0,x&A)); v=root((1,x&B))
        if u==v:return False
        parent[u]=v
    return True

def threshold(S,n):
    mask=(1<<n)-1
    for t in range(n+1):
        for E in combinations(range(n),t):
            keep=mask^sum(1<<j for j in E)
            for A in subs(keep):
                B=A^keep
                if A<=B and not forest(S,A,B):
                    return t
    return n+1

def cycle_cost(S,n):
    r=min(((a^b).bit_count() for a,b in combinations(S,2)),default=n+1)
    for k in range(4,len(S)+1,2):
        for Q in combinations(S,k):
            for T in permutations(Q[1:]):
                if T[0]>T[-1]:continue
                T=(Q[0],)+T
                P=R=0
                for j in range(0,k,2):
                    P|=T[j]^T[j+1]
                    R|=T[j+1]^T[(j+2)%k]
                r=min(r,(P&R).bit_count())
                if not r:return 0
    return r

def moments(S,sign,A,B):
    rows=sorted({x&A for x in S})
    cols=sorted({x&B for x in S})
    M={(x&A,x&B):z for x,z in zip(S,sign)}
    assert len(M)==len(S)
    V=[[M.get((a,b),0) for b in cols] for a in rows]
    if len(cols)<len(rows):V=list(zip(*V))
    def mul(X,Y):
        C=list(zip(*Y))
        return [[sum(a*b for a,b in zip(r,c)) for c in C] for r in X]
    G=mul(V,list(zip(*V)))
    R=G;out=[]
    for j in range(len(G)):
        out.append(sum(r[i] for i,r in enumerate(R)))
        if j+1<len(G):R=mul(R,G)
    return tuple(out)

def small():
    for n in range(1,5):
        counts=Counter(); checked=0
        for size in range(2,2**n+1):
            for S in combinations(range(2**n),size):
                e=threshold(S,n)
                counts[e]+=1
                if size<=6:
                    assert e==cycle_cost(S,n)
                    checked+=1
                if 3*e>n:
                    assert len({x^y for x,y in combinations(S,2)})==comb(size,2)
                if n<=3:
                    # Detect changes by a single sign flip and exact power traces.
                    for A in range(1,2**(n-1)):
                        B=(2**n-1)^A
                        z=[1]*size
                        ref=moments(S,z,A,B)
                        same=all(moments(S,z[:j]+[-1]+z[j+1:],A,B)==ref
                                 for j in range(size))
                        assert same==forest(S,A,B)
        print('n',n,'supports',sum(counts.values()),'minimum deletions',sorted(counts.items()),
              'independent cycle checks',checked)
    S=(0,1,5,6,10,8) # six edges 00-00, 00-01, 01-01, 01-10, 10-10, 10-00
    assert all(forest(U,A,15^A) for U in combinations(S,4) for A in range(1,8))
    a=moments(S,[1]*6,3,12)
    b=moments(S,[-1]+[1]*5,3,12)
    assert a[:2]==b[:2] and a[2]!=b[2]
    print('6-cycle support',S,'trace moments',a,b)
def linear():
    n,k=7,3
    S=[sum(((x&i).bit_count()%2)<<(i-1) for i in range(1,8)) for x in range(8)]
    assert threshold(S,n)==2
    assert min((x&y).bit_count() for x,y in combinations(S[1:],2))==2
    number=0
    for E in [0]+[1<<i for i in range(7)]:
        keep=127^E
        for A in subs(keep):
            B=A^keep
            if A>B:continue
            assert len({x&A for x in S})==8 or len({x&B for x in S})==8
            number+=1
    print('simplex [7,3] minimum deletions 2, unordered cuts after 0/1 deletions',number)
    # Fourier-transform the four parity coordinates. Directly check ALL 256 sign functions.
    H=(3,5,6,7)
    parity=[sum(((x&i).bit_count()%2)<<j for j,i in enumerate(H)) for x in range(8)]
    count=0
    for z in product((-1,1),repeat=8):
        dense=[z[x]*(-1)**((parity[x]&y).bit_count()) for y in range(16) for x in range(8)]
        if count==0:ref=[moments(range(128),dense,A,127^A) for A in range(1,64)]
        for A,v in enumerate(ref,1):
            assert moments(range(128),dense,A,127^A)==v
        count+=1
    print('all signs',count,'times 63 nontrivial cuts',count*63,'exact dense spectra')
def probability():
    for h in range(2,6):
        bad=0
        for z in product((0,1),repeat=2*h):
            bad+=int(any(z[j]!=z[j+1] for j in range(0,2*h,2)) and
                     any(z[j+1]!=z[(j+2)%(2*h)] for j in range(0,2*h,2)))
        assert bad==2**(2*h)-2**(h+1)+2
        print('cycle length',2*h,'blocked patterns',bad,'of',2**(2*h))
    assert sum((z[0]!=z[1] or z[2]!=z[3]) and (z[1]!=z[2] or z[3]!=z[4])
               for z in product((0,1),repeat=5))==18
    assert sum(any(z[i]!=z[i+1] for i in (0,2,4)) and any(z[i]!=z[i+1] for i in (1,3,5))
               for z in product((0,1),repeat=7))==98
    for j,q in ((4,Fraction(5,8)),(6,Fraction(25,32)),(7,Fraction(49,64))):
        assert 4/(27*q*(1-q)**2)>Fraction(32,27)**(j-1)
    # Union bound for maps m -> r redundant bits, using exact binomial tails.
    m,r,t=12,4096,1664
    D=sum(comb(r,j) for j in range(t+1))
    assert 2**(2*m)*D*100 < 2**r
    # Four-cycle, then a four-transition path on five different words.
    for count,b,c in [(4,10,6),(5,18,14)]:
        N=sum(comb(r,j)*b**j*c**(r-j) for j in range(t+1))
        assert 2**(count*m)*N*100 < 2**(count*r)
    print('union bound < 3/100 for m,r,t =',m,r,t)
if __name__=='__main__':
    small();linear();probability()
