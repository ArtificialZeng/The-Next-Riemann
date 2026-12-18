import sys as _sys
from pathlib import Path as _Path
_sys.path.insert(0, str(_Path(__file__).resolve().parent))
"""Exact cut enumeration, integer energy checks and certified subgroup spectrum."""
from verify_05 import prime,gen,energy
from flint import arb, acb, ctx
import sys
import csv
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from itertools import combinations
from math import isqrt

ctx.prec=160
OUT=Path(__file__).resolve().parent

def cut(p,kernel):
    # Enumerate all nonempty A, all sizes of B, and the exact two most
    # extreme B sums of each size via sorted column sums.
    best=F(0)
    witness=None
    rows=[[kernel(x,y) for y in range(p)] for x in range(p)]
    c=[0]*p
    old=0
    for step in range(1,1<<p):
        g=step^(step>>1)
        d=g^old
        sign=1 if g&d else -1
        c=[a+sign*b for a,b in zip(c,rows[d.bit_length()-1])]
        old=g
        i=g.bit_count()
        s=sorted(c)
        lo=hi=0
        for j in range(1,p+1):
            lo+=s[j-1]
            hi+=s[-j]
            z=max(abs(lo),abs(hi))
            den=i*j*max(i,j)
            if z*z*best.denominator>best.numerator*den:
                best=F(z*z,den)
                A=[a for a in range(p) if g>>a&1]
                B=sorted(range(p),key=lambda b:c[b],reverse=abs(hi)>=abs(lo))[:j]
                assert abs(sum(rows[a][b] for a in A for b in B))==z
                witness=(A,B,z)
    return best,witness

def algebra(p):
    n=p-1
    residues={x*x%p for x in range(1,p)}
    chi=lambda a:0 if a%p==0 else (1 if a%p in residues else -1)
    K=np.array([[chi(x-y) for y in range(p)] for x in range(p)],dtype=np.int64)
    assert np.array_equal(K@K.T,p*np.eye(p,dtype=np.int64)-1)
    out=[]
    if p<=17:
        for label,kernel in [('Paley',lambda x,y:chi(x-y)),
                             ('two_shifts',lambda x,y:chi((x-y)*(x-y+1))),
                             ('mixed',lambda x,y:chi((x-y)*(x*y+1))),
                             ('rank_one',lambda x,y:chi(x*y))]:
            best,(A,B,z)=cut(p,kernel)
            out.append([label,p,str(best),A,B,z])
    return out

def energy_averaging(p):
    # Check pointwise domination, second moments and mass before the
    # spectral estimate in (7). No nonprincipal Fourier maximum is used.
    n=p-1
    g=gen(p)
    seq=[pow(g,i,p) for i in range(n)]
    tested=0
    for mask in range(1,1<<n):
        A=[seq[j] for j in range(n) if mask>>j&1]
        B={a*b%p for a in A for b in A}
        M,m=len(A),len(B)
        diff=lambda C:[sum(1 for x in C if (x-z)%p in C) for z in range(p)]
        r=diff(set(A))
        R=diff(B)
        z=[sum(R[(a*b)%p] for a in A) for b in seq]
        assert all(M*r[i]<=t for i,t in zip(seq,z))
        assert sum(r[i]**2 for i in seq)*M*M<=sum(t*t for t in z)
        # Exact equality for the total mass and nonnegative variance.
        assert sum(z)==M*m*(m-1)
        assert n*sum(t*t for t in z)>=sum(z)**2
        tested+=1
    return tested

def subgroup(p):
    g=gen(p)
    n=p-1
    ind={pow(g,j,p):j for j in range(n)}
    roots=[acb(0,arb.pi()*2*j/n).exp() for j in range(n)]
    bestlo=arb(0)
    besthi=arb(0)
    witness=None
    count=0
    for h in range(1,n+1):
        if n%h:
            continue
        r=n//h
        H=[pow(g,r*j,p) for j in range(h)]
        # Identity for Parseval on H-cosets. This exact computation checks
        # the subgroup energy formula against direct pair differences.
        freq=[sum(1 for x in H if (x-pow(g,t,p))%p in H) for t in range(r)]
        E=sum(a*a for a in freq)*h+h*h
        assert E==energy(H,p)[0] and sum(freq)==h-1
        if h>=2:
            assert n*(E-h*h)>=h*h*(h-1)**2
        for c in range(r):
            a=pow(g,c,p)
            indices=[(j,ind[(1-a*v)%p]) for j,v in enumerate(H) if a*v%p!=1]
            for k in range(1,n):
                # Exact character phases via table of roots of unity in Arb.
                total=arb(0)
                for w in range(h):
                    s=sum((roots[(k*b+w*j*r)%n] for j,b in indices),acb(0))
                    q=(s.real**2+s.imag**2)/h
                    total+=q
                    if q.lower()>bestlo:
                        bestlo=q.lower()
                        witness=(h,c,k,w)
                    if q.upper()>besthi:
                        besthi=q.upper()
                    count+=1
                assert total.contains(len(indices))
    assert besthi-bestlo<arb("1e-34") and bestlo>0
    return [p,count,*witness,str(bestlo.floor()),(bestlo.union(besthi)).str(15)]

def run():
    print("Arb bits",ctx.prec,flush=True)
    S=0
    C=0
    T=0
    with (OUT/"cuts_05.csv").open("w") as f,(OUT/"subgroups_05.csv").open("w") as u:
        a,b=csv.writer(f),csv.writer(u)
        a.writerow(["family","p","squared_cut","A","B","absolute_sum"])
        b.writerow(["p","count","h","coset_exponent","character","twist","floor_lower","max_squared_ratio"])
        for p in range(3,104,2):
            if not prime(p):
                continue
            rows=algebra(p)
            a.writerows(rows)
            C+=len(rows)
            if p<=13:
                T+=energy_averaging(p)
            entry=subgroup(p)
            b.writerow(entry)
            S+=entry[1]
            print(*entry,flush=True)
    print("total spectra evaluated",S,"exact cut maxima",C,"energy averages",T)

if __name__=="__main__":
    run()
