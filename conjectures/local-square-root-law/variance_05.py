import sys as _sys
from pathlib import Path as _Path
_sys.path.insert(0, str(_Path(__file__).resolve().parent))
"""Exact D_p from DELIV-05 Eq. (9). Unordered support sets, all three arbitrary within size constraints."""
import itertools as it
import math
from fractions import Fraction as F
from verify_05 import gen
import numpy as np

def affine_reps(p,maxsize):
    for k in range(1,maxsize+1):
        pool=set(it.combinations(range(p),k))
        while pool:
            A=min(pool)
            yield A
            for a in range(1,p):
                for b in range(p):
                    pool.discard(tuple(sorted((a*x+b)%p for x in A)))

def by_hand(p,A,B,C):
    n=p-1
    r=[0]*p
    for x in A:
        for y in B:
            for z in C:
                r[(x-y)*z%p]+=1
    return F(n*sum(a*a for a in r[1:])-sum(r[1:])**2,
             n*len(A)*len(B)*len(C)*max(len(A),len(B))),r

def exhaustive(p):
    n=p-1
    c=n//2
    g=gen(p)
    exps=[pow(g,i,p) for i in range(n)]
    sets={}
    for positions in it.combinations(range(n),c):
        S=set(positions)
        corr=tuple(sum((i+j)%n in S for i in S) for j in range(n))
        sets[corr]=tuple(sorted(exps[i] for i in S))
    K=np.array(list(sets),dtype=np.int64).T
    Csets=list(sets.values())
    best=F(0)
    count=0
    acount=0
    # Complementing either side changes centered counts only by sign.
    # Permuting A,B just sends w to -w. Simultaneous affine maps permute
    # nonzero output w by their scale. These give exhaustive orbit reduction.
    sub={b:np.array(list(it.combinations(range(p),b)),dtype=int) for b in range(1,c+1)}
    for A in affine_reps(p,c):
        acount+=1
        m=len(A)
        mask=np.zeros(p,dtype=np.int64)
        mask[list(A)]=1
        D=mask[(np.array(exps)[None,:]+np.arange(p)[:,None])%p]
        for b in range(1,m+1):
            B=sub[b]
            d=D[B].sum(axis=1)
            dc=np.stack([(d*np.roll(d,j,axis=1)).sum(axis=1) for j in range(n)],axis=1)
            num=n*(dc@K)-(c*d.sum(axis=1,keepdims=True))**2
            assert num.min()>=0
            count+=num.size
            i,j=map(int,np.unravel_index(num.argmax(),num.shape))
            q=F(int(num[i,j]),n*m*b*c*m)
            if q>best:
                best=q
                support=(A,tuple(map(int,B[i])),Csets[j])
                value,r=by_hand(p,*support)
                assert value==best
    assert best>=F(1,2)
    if p<=7:
        W=[T for k in range(1,p+1) for T in it.combinations(range(p),k)]
        assert max(by_hand(p,A,B,C)[0] for A in W for B in W for C in it.combinations(range(1,p),c))==best
    print("p",p,"D_p",best,"A B C",support,"counts including zero",r)
    print("  raw triples",(2**p-1)**2*math.comb(n,c),"affine A representatives",acount,
          "C correlations",len(sets),"scored pairs of correlation vectors",count,flush=True)
    return best

if __name__=="__main__":
    for p in (3,5,7,11,13):
        exhaustive(p)
