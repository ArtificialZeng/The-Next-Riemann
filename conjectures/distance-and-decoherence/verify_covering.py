"""Finite regression by enumeration of all basic measures, standard library only."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod
import sys

def binom(n,i):
    return 0 if i<0 else comb(n,i)

def D(n,i):
    return binom(n,i)-binom(n,i-1)

def ray(n,k,r,shift=False):
    N=n-1+k%2
    s=(k+1)//2
    a,b=1,N-2*r
    for j in range(1,s):
        if b<=0:
            return False
        if shift:
            a,b=b,(N-2*r)*D(N,j)*b-(N*D(N-1,j-1))**2*a
        else:
            a,b=b,(N-2*r)*b-j*(N+1-j)*a
    return b>=0

def floor_root(n,k):
    return max(r for r in range(n//2+1) if ray(n,k,r))

def basic(n,k):
    # Every extreme point has at most k+1 atoms. Pad by arbitrary unused nodes.
    for nodes in combinations(range(n+1),k+1):
        v=[]
        for i in nodes:
            others=tuple(j for j in nodes if j!=i)
            den=prod(i-j for j in others)
            v_i=F(comb(n,i),2**n)+F(sum(comb(n,x)*prod(x-j for j in others)
                                      for x in range(n+1) if x not in nodes),den*2**n)
            if v_i<0:
                break
            if v_i:
                v.append((i,v_i))
        else:
            assert all(sum(x**m*w for x,w in v)==F(sum(x**m*comb(n,x) for x in range(n+1)),2**n)
                       for m in range(k+1))
            yield tuple(v)

def objective(v,z):
    return sum(w*z**i for i,w in v)

def cdf_integer_rates(rates,z):
    # Partial fractions of product_a a/(s+a), z=exp(-t), distinct rates.
    return 1-sum(z**a*prod(F(b,b-a) for b in rates if b!=a) for a in rates)

def interpolation_check(n,k):
    # Independent dual enumeration for the upper envelope, including zero-weight contacts.
    z=F(2,5)
    for roots in combinations(range(1,n+1),k):
        poly=[prod(F(a-j,a) for a in roots) for j in range(n+1)]
        if min(poly)<0:
            continue
        nodes=(0,)+roots
        for j in range(1,n+1):
            if not poly[j]:
                continue
            interp=sum(z**x*prod(F(j-a,x-a) for a in nodes if x!=a) for x in nodes)
            assert interp-z**j==poly[j]*cdf_integer_rates(roots+(j,),z)
            yield 1

def check(n,k):
    V=set(basic(n,k))
    R=max(v[0][0] for v in V)
    ub=floor_root(n,k)
    assert R in (ub,ub-1), (n,k,R,ub)
    band=max(min(v[0][0],n-v[-1][0]) for v in V)
    if k%2 and k<n:
        assert band>=ub-1,(n,k,band,ub)
    if n*k>=73:
        assert (n-2*band)**2<=4*n*k
    M=max(dict(v).get(0,0) for v in V)
    vals=[F(1,7),F(1,3),F(2,3),F(9,10)]
    for z in vals:
        pivot=lambda v:objective(v,z)
        lo=min(V,key=pivot)
        hi=max(V,key=pivot)
        assert lo[0][0]==R and hi[0]==(0,M)
        if z==vals[0]:
            extremizers=(lo,hi)
        assert extremizers==(lo,hi)
        B=((1+z)/2)**n
        assert pivot(lo)<=B<=pivot(hi)<=B+M
    return R,ub,len(V)

def main():
    print(sys.version.split()[0],"exact integer and rational arithmetic, deterministic")
    count=total=0
    gaps=[]
    for n in range(1,14):
        for k in range(1,n+1):
            R,ub,size=check(n,k)
            count+=1
            total+=size
            if R<ub:
                gaps.append((n,k,R,ub))
    print("All basic measures from all padded node sets for 1<=k<=n<=13")
    print("parameter pairs",count,"distinct vertices summed over pairs",total)
    print("common extremizers at 4 z, R and M, upper envelope: pass")
    print("symmetric band check on basic measures: pass")
    print("strict gaps (n,k,R,floor xi)",gaps)
    print("nontrivial interpolation error identities at z=2/5 through n=11",
          sum(sum(interpolation_check(n,k)) for n in range(1,12) for k in range(1,n+1)))
    tests=0
    bands=0
    for n in range(1,121):
        for k in range(1,n+1):
            N=n-1+k%2
            s=(k+1)//2
            r=floor_root(n,k)-1
            if r>0:
                assert r<=n-k and (N-2*s)**2>=N and N-2*s>=0
                assert ray(n,k,r,True),(n,k,r)
                tests+=1
            if n*k>=73 and 4*k<n:
                ell=k+1-k%2
                t=max(0,floor_root(n,ell)-1)
                assert n-2*t>=ell and (n-2*t)**2<=4*n*k
                assert t==0 or ray(n,ell,t,True)
                bands+=1
    print("nontrivial shifted PSD tests via integer leading minors through n=120",tests,"pass")
    print("nonvacuous symmetric band tests for nk>=73, k<n/4 through n=120",bands,"pass")

if __name__=="__main__":
    main()
