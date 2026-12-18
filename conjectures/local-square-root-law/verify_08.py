"""Exact multiplicities for pure-unit boxes. No log approximation decides an identity.
Usage: python3 verify_08.py small | lift | mod | full. Outputs in script directory.
"""
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from pathlib import Path
import sys, csv
import flint
from flint import arb, ctx, fmpz_poly
import sympy as sp
import numpy as np

OUT=Path(__file__).resolve().parent
D=[prod(a for j,a in enumerate([2,3,5,7]) if i>>j&1) for i in range(16)]
U=[(1,0),(1,1),(2,1),(5,2),(2,1),(3,1),(4,1),(11,2),
   (8,3),(15,4),(55,12),(13,2),(6,1),(251,30),(41,4),(29,2)]
assert all(abs(a*a-d*b*b)==1 for d,(a,b) in zip(D,U))
def save(name,rows):
    with (OUT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)

def overlap(w,r,t,s):
    # a=b+r, a'=b'+t, b'+c'=b+c+s, each exponent in [0,w).
    def mass(r,u):
        return max(0,min(w-1,w-1-r,u)-max(0,-r,u-w+1)+1)
    return sum(mass(r,u)*mass(t,u+s) for u in range(2*w-1))

def multiply_unit(v,i,s):
    if not s:
        return v
    a,b=U[i]
    if s<0:
        n=a*a-D[i]*b*b
        a,b=n*a,-n*b
    for _ in range(abs(s)):
        v=tuple(a*x+b*D[(i^j)&i]*v[i^j] for j,x in enumerate(v))
    return v

def monomial(exps,d):
    v=(1,)+(0,)*(d-1)
    for i,r in enumerate(exps,1):
        v=multiply_unit(v,i,r)
    return v

def walsh(v):
    a=v[:]
    m=1
    while m<len(v):
        for i in range(0,len(v),m*2):
            for j in range(i,i+m):
                a[j],a[j+m]=a[j]+a[j+m],a[j]-a[j+m]
        m*=2
    return a

def canonical(coeff,roots,den):
    # Log images in a totally real multiquadratic field. The phase 1/7
    # only chooses a fundamental domain. An ambiguous floor raises.
    y=walsh([a*b for a,b in zip(coeff,roots)])
    z=walsh([abs(a).log() for a in y])
    t=[]
    for i,n in enumerate(den,1):
        k=(z[i]/n+arb(1)/7).floor().unique_fmpz()
        assert k is not None, (coeff,i)
        t.append(int(k))
    for i,r in enumerate(t,1):
        coeff=multiply_unit(coeff,i,-r)
    return coeff,tuple(t)

def lift(k,w):
    d=1<<k.bit_length()
    ctx.prec=384
    roots=[arb(a).sqrt() for a in D[:d]]
    den=[d*(a+b*roots[i]).log() for i,(a,b) in enumerate(U[1:k+1],1)]
    groups=defaultdict(list)
    for r in product(range(1-w,w),repeat=k):
        if not any(r):
            continue
        m=monomial(r,d)
        coeff=(m[0]-1,)+m[1:]
        key,shift=canonical(coeff,roots,den)
        groups[key].append((r,shift))
    rad=range(1-w,w)
    lut={(r,t,s):overlap(w,r,t,s) for r,t,s in product(rad,rad,range(2-2*w,2*w-1))}
    g=w**k
    deg=non=nr=mx=0
    witness=None
    for cl in groups.values():
        for (r,u),(t,v) in product(cl,repeat=2):
            # (e^r-1)/(e^t-1)=e^(u-v), hence b'+c'=b+c+u-v.
            h=prod(lut.get((a,b,c-e),0) for a,b,c,e in zip(r,t,u,v))
            if r==t:
                deg+=h
            elif h:
                nr+=1
                non+=h
                if h>mx:
                    mx=h
                    witness=(r,t,tuple(a-b for a,b in zip(u,v)))
    assert deg==((w**4+w**2)//2)**k-((2*w**3+w)//3)**k
    assert non<=nr*g**3
    print('lift',d,k,w,'classes',len(groups),'max class',max(map(len,groups.values())),
          'witness',witness,flush=True)
    return dict(d=d,k=k,w=w,g=g,labels=(2*w-1)**k-1,classes=len(groups),
                z_count=nr,largest_fibre=mx,deg=deg,non=non,S=deg+non,
                non_ratio=str(Fraction(non,g**4)),ratio=str(Fraction(deg+non,g**4)),
                approx=(deg+non)/g**4)

def direct(k,w):
    d=1<<k.bit_length()
    V=list(product(range(w),repeat=k))
    powers={v:monomial(v,d) for v in product(range(2*w-1),repeat=k)}
    def times(a,c):
        return powers[tuple(x+y for x,y in zip(a,c))]
    z=Counter()
    for a,b,c in product(V,repeat=3):
        if a!=b:
            z[tuple(i-j for i,j in zip(times(a,c),times(b,c)))]+=1
    return sum(i*i for i in z.values())

def real_tests(big):
    rows=[]
    for k,w in ([(2,2),(3,2),(3,3),(7,2),(7,3),(10,2),(11,2),(12,2)] if big
                 else [(2,2),(3,2),(3,3),(4,2)]):
        t=lift(k,w)
        if k<=4:
            assert direct(k,w)==t['S']
        print(t,flush=True)
        rows.append(t)
        if big:
            save('units_lift_08.csv',rows)

def embed(p,k,w,xyz):
    assert len(xyz)==k.bit_length()
    S=[1]
    for i in range(1,k+1):
        a,b=U[i]
        z=(a+b*prod(t for j,t in enumerate(xyz) if i>>j&1))%p
        S=[s*pow(z,j,p)%p for j in range(w) for s in S]
    return S

def cyc(a,b):
    n=len(a)
    c=fmpz_poly(a)*fmpz_poly(b)
    result=np.zeros(len(a)*2,dtype=np.int64)
    z=c.coeffs()
    result[:len(z)]=np.asarray(z,dtype=np.int64)
    return result[:n]+result[n:]

def calc(p,M,L):
    n=p-1
    v=np.zeros(p,dtype=np.int64)
    v[L]=1
    g=len(L)
    assert v.sum()==g and v[0]==0 and g**3<2**63
    a=v[M]
    inv=lambda x:np.roll(x[::-1],1)
    d=cyc(v.tolist(),inv(v).tolist())
    assert d[0]==g and d.sum()==g*g
    r=cyc(d[M].tolist(),a.tolist())
    assert r.sum()==g*g*(g-1)
    S=sum(int(t)**2 for t in r)
    h=cyc(a.tolist(),inv(a).tolist())
    assert h[0]==g and h.sum()==g*g
    # Same orientation, reversed orientation and their intersection.
    l=np.roll(h,n//2)
    same=int((h*h*(h-1)).sum())
    opp=int((h*l*(l-1)).sum())
    symmetric=a*np.roll(a,n//2)
    double=0 if not np.any(symmetric) else int(h@cyc(symmetric.tolist(),inv(symmetric).tolist()))
    deg=same+opp-double
    assert 0<=deg<=S and 0<=double<=min(opp,same)
    ups=Fraction(S,g**4)-Fraction((g-1)**2,n)
    assert ups>=0
    return dict(same=same,opp=opp,intersection=double,deg=deg,non=S-deg,S=S,
                Upsilon=str(ups),approx=float(ups))
def minitest():
    import itertools
    for p in (3,5,7):
        M=np.asarray([pow(int(sp.primitive_root(p)),i,p) for i in range(p-1)])
        for mask in range(1,1<<(p-1)):
            A=[i+1 for i in range(p-1) if mask>>i&1]
            z=calc(p,M,A)
            c=Counter()
            for x,y,a in product(A,repeat=3):
                if x!=y:
                    c[x*a%p,y*a%p]+=1
            same=opp=inter=S=0
            b=Counter()
            for (u,v),s in list(c.items()):
                b[(u-v)%p]+=s
                same+=s*s
                opp+=s*c[-v%p,-u%p]
                if (u+v)%p==0:
                    inter+=s*s
            assert (same,opp,inter,sum(s*s for s in b.values()))==(
                   z['same'],z['opp'],z['intersection'],z['S'])
        print('exhaustive degenerate and nondegenerate test',p,(1<<(p-1))-1)
def modular():
    minitest()
    rows=[]
    keys=['d','k','w','g','p','valid','roots','same','opp','intersection','deg','non','S',
          'Upsilon','approx']
    for p in [100129,250031,500111,1000151,2000039,4000079,4001639]:
        assert sp.isprime(p)
        g0=int(sp.primitive_root(p))
        # Blocked modular powers, bounded 64-bit intermediate.
        b=4096
        M=np.array([pow(g0,j*b,p) for j in range((p-2)//b+1)])[:,None]
        M=(M*np.array([pow(g0,j,p) for j in range(b)])[None,:]%p).ravel()[:p-1]
        assert 0 not in M
        roots=[sp.sqrt_mod(d,p,all_roots=True) for d in (2,3,5,7)]
        assert all(len(z)==2 for z in roots)
        for k,w in [(7,2),(7,3),(10,2),(11,2),(12,2),(15,2)]:
            d=1<<k.bit_length()
            row={name:'' for name in keys}
            row.update(d=d,k=k,w=w,g=w**k,p=p,valid=0)
            for xyz in product(*roots[:k.bit_length()]):
                L=embed(p,k,w,xyz)
                if len(set(L))!=w**k:
                    continue
                row['valid']+=1
                if row['valid']==1:
                    row.update(roots=' '.join(map(str,xyz)))
                    row.update(calc(p,M,L))
            rows.append(row)
            print(p,k,w,row['valid'],row['Upsilon'],flush=True)
            save('units_mod_08.csv',rows)
if __name__=='__main__':
    mode=sys.argv[1] if len(sys.argv)>1 else 'full'
    assert mode in ('full','mod','lift','small')
    print('python',sys.version.split()[0],'flint',flint.__version__,'numpy',np.__version__,
          'sympy',sp.__version__)
    if mode in ('full','lift','small'):
        real_tests(mode!='small')
    if mode in ('full','mod'):
        modular()
    if mode=='small':
        minitest()
