"""Finite tests for (L). Run with Python 3.10+, python-flint, numpy and sympy.
Exact integer ring arithmetic and finite convolution. Floating spectral probes.
All outputs are relative to this script. No network and no subprocesses.
"""
from pathlib import Path
from itertools import product
from fractions import Fraction
from math import prod, sqrt, gcd
import csv
import sys
import flint
from flint import arb, arb_mat, fmpz_poly, ctx
import sympy as sp
import numpy as np

OUT = Path(__file__).resolve().parent
ctx.prec = 160
SEED = 20261218
FIELDS = {
    2: ([-2,0,1], [[1,1]], 8),
    3: ([-1,-2,1,1], [[0,1],[1,1]], 7),
    4: ([2,0,-4,0,1], [[1,1],[-1,1],[-1,-1,1]], 16)
}
# Each pair is (unit-side length, additive-side length).
SHAPES = {2: [(3,3),(5,5),(7,7),(9,9)], 3: [(2,2),(3,3),(4,3),(5,3)],
          4: [(2,2),(3,2),(4,2),(2,3)]}
LEVELS = [2000,5000,10000,20000,40000,60000,80000,100000]

def save(name, records):
    with (OUT/name).open('w',newline='') as f:
        w = csv.DictWriter(f, fieldnames=records[0].keys())
        w.writeheader()
        w.writerows(records)

def ev(a,t):
    z=0
    for c in reversed(a):
        z=z*t+c
    return z

def boxes(d):
    f,units,_ = FIELDS[d]
    T=sp.Symbol("t")
    poly=sp.Poly(ev(f,T),T)
    assert poly.is_irreducible
    roots=fmpz_poly(f).complex_roots()
    assert len(roots)==d and all(z.imag.is_zero() and m==1 for z,m in roots)
    norms=[int(poly.resultant(sp.Poly(ev(u,T),T))) for u in units]
    assert all(abs(a)==1 for a in norms)
    det=arb_mat([[abs(ev(u,z.real)).log() for z,_ in roots[:-1]] for u in units]).det()
    assert abs(det)>0
    print('d',d,'norms',norms,'log minor',det)
    def vec(h):
        return tuple(int(h[i]) for i in range(d))
    def mul(x,y):
        return vec(fmpz_poly(list(x))*fmpz_poly(list(y)) % fmpz_poly(f))
    def power(u,n):
        a=vec(fmpz_poly([1]))
        for _ in range(n):
            a=mul(a,u)
        return a
    for w,b in SHAPES[d]:
        G={prod_in_ring(elts,mul) for elts in product(*[
            [power(u,i) for i in range(w)] for u in units])}
        assert len(G)==w**(d-1)
        # Lean translation keeps the zero vector outside the box.
        P={(v[0]+b+1,)+v[1:] for v in product(range(-(b//2),b-(b//2)),repeat=d)}
        A={mul(g,v) for g in G for v in P}
        assert (0,)*d not in A
        yield (w,b),sorted(A)

def prod_in_ring(elts,mul):
    z=elts[0]
    for a in elts[1:]:
        z=mul(z,a)
    return z

def cyclic(a,b):
    m=len(a)
    assert len(b)==m
    h=fmpz_poly(a)*fmpz_poly(b)
    return [int(h[i]+h[i+m]) for i in range(m)]

def count(p,A,g,brute=False):
    M=len(A)
    assert 0 not in A and M>1
    ind=[int(i in A) for i in range(p)]
    sums=cyclic(ind,ind)
    dif=cyclic(ind,ind[:1]+ind[:0:-1])
    gp=[1]
    for _ in range(p-2):
        gp.append(gp[-1]*g%p)
    assert len(set(gp))==p-1
    e=[ind[v] for v in gp]
    prods=cyclic(e,e)
    r=cyclic([dif[v] for v in gp],e)
    assert sum(sums)==sum(prods)==sum(dif)==M**2 and dif[0]==M
    total=M*M*(M-1)
    assert sum(r)==total
    if brute:
        c=[0]*p
        for x,y,z in product(A,repeat=3):
            c[(x-y)*z%p]+=1
        assert [c[v] for v in gp]==r and c[0]==M*M
        assert len({(x+y)%p for x in A for y in A})==sum(map(bool,sums))
        assert len({x*y%p for x in A for y in A})==sum(map(bool,prods))
    L2=sum(v*v for v in r)
    ups=Fraction((p-1)*L2-total**2,(p-1)*M**4)
    assert ups>=0
    return dict(M=M,add=sum(map(bool,sums)),mul=sum(map(bool,prods)),
                nonzero_image=sum(map(bool,r)),sum_r=total,sum_r2=L2,
                Upsilon=str(ups),approx=float(ups),brute=int(brute))

def fields():
    rows=[]
    for d,(f,units,mod) in FIELDS.items():
        B=dict(boxes(d))
        print('box sizes',[(k,len(v)) for k,v in B.items()])
        for level in LEVELS:
            p=int(sp.nextprime(level))
            while p%mod not in (1,mod-1):
                p=int(sp.nextprime(p))
            roots=[a for a in range(p) if ev(f,a)%p==0]
            assert len(roots)==d
            g=int(sp.primitive_root(p))
            for (w,b),A in B.items():
                images=[{ev(v,a)%p for v in A} for a in roots]
                good=[i for i,Y in enumerate(images) if len(Y)==len(A) and 0 not in Y]
                row=dict(d=d,p=p,w=w,b=b,G=w**(d-1),P=b**d,ring_M=len(A),
                         roots=' '.join(map(str,roots)),valid=len(good),root='')
                if good:
                    i=good[0]
                    row.update(root=roots[i])
                    row.update(count(p,images[i],g,brute=(len(A)<=40 or (d==4 and w==b==2))))
                else:
                    row.update({k:'' for k in ('M','add','mul','nonzero_image','sum_r',
                                                  'sum_r2','Upsilon','approx','brute')})
                rows.append(row)
            save('boxes_06.csv',rows)
    for d in FIELDS:
        valid=[a for a in rows if a['d']==d and a['valid']]
        peak=max(valid,key=lambda a:a['approx'])
        print('d',d,'valid',len(valid),'of',len(LEVELS)*len(SHAPES[d]),
              'brute',sum(a['brute'] for a in valid),'peak',peak,flush=True)
    return rows

def kernels(p):
    x=np.arange(p,dtype=np.int64)[:,None]
    y=x.T
    g=int(sp.primitive_root(p))
    sq=np.zeros(p,bool)
    sq[(y*y)%p]=True
    def unique(coeff,deg):
        # Evaluate the polynomial at all w, bucket by (x,-w^deg-coeff*w).
        buckets=(p*x+(-pow_mod(y,deg,p)-coeff*y)%p).ravel()
        freq=np.bincount(buckets,minlength=p*p)
        answer=np.zeros(p*p,dtype=np.int64)
        answer[buckets]=np.tile(y.ravel(),p)
        answer[freq!=1]=0
        return answer.reshape(p,p)
    cubic=unique(x,3)
    quartic=unique(x+1,4)
    # Biquadratic in w with a separate quadratic-residue selector.
    # First require a unique nonzero square t solving t^2+x*t+y=0.
    # Then return t (a unique value, though there are two witnesses w^2=t).
    t=np.flatnonzero(sq)[1:][None,:]
    ix=(p*x+(-t*t-x*t)%p).ravel()
    freq=np.bincount(ix,minlength=p*p)
    bi=np.zeros(p*p,dtype=np.int64)
    bi[ix]=np.tile(t.ravel(),p)
    bi[freq!=1]=0
    bi=bi.reshape(p,p)
    if p<=101:
        for i in range(p):
            for j in range(p):
                for deg,coeff,M in [(3,i,cubic),(4,i+1,quartic),(2,i,bi)]:
                    roots=[w for w in range(p) if (pow(w,deg,p)+coeff*w+j)%p==0
                           and (deg!=2 or (w!=0 and sq[w]))]
                    assert M[i,j]==(roots[0] if len(roots)==1 else 0)
    inverse=np.array([pow(i,p-2,p) for i in range(p)])
    # Choose a nonsingular cubic over each prime.
    assert (4+27*g*g)%p!=0 or (4+27)%p!=0
    b=g if (4+27*g*g)%p else 1
    return g,dict(cubic=cubic,quartic=quartic,biquad=bi,
                  rational=((x+g*y+1)*inverse[(x*y+g)%p])%p,
                  elliptic=(y*y-x*x*x-x-b)%p)

def pow_mod(z,k,p):
    r=np.ones_like(z)
    for _ in range(k):
        r=(r*z)%p
    return r

def sparse_probe(M,rng):
    # For square supports, the two sides are selected separately. Rectangles
    # can always be padded to a square without increasing the denominator.
    p=len(M)
    best=(-1,None,None)
    def top(v,m):
        return np.argpartition(abs(v),-m)[-m:]
    sizes=sorted(set([2,4,8,16,32,64,128,256,512,p//3,int(sqrt(p))]))
    for m in sizes:
        if m>=p:
            continue
        for attempt in range(3):
            if attempt==0:
                B=np.arange(m)
                v=np.ones(m)/sqrt(m)
            else:
                B=rng.choice(p,m,replace=False)
                v=np.exp(2j*np.pi*rng.random(m))/sqrt(m)
            for step in range(6):
                u=M[:,B]@v
                A=top(u,m)
                nu=np.linalg.norm(u[A])
                if nu<1.e-12:
                    break
                v=(u[A].conj()/nu)@M[A,:]
                B=top(v,m)
                nv=np.linalg.norm(v[B])
                if nv<1.e-12:
                    break
                v=v[B].conj()/nv
                if nv/sqrt(m)>best[0]:
                    best=(nv/sqrt(m),A.copy(),B.copy())
    _,A,B=best
    ratio=np.linalg.svd(M[np.ix_(A,B)],compute_uv=False)[0]/sqrt(len(A))
    return ratio,A,B

def spectra():
    rows=[]
    arrays={}
    primes=(43,73,101,137,193,241,337,433,577,769,1009)
    for p in primes:
        g,instances=kernels(p)
        el=np.array([pow(g,j,p) for j in range(p-1)])
        for exponent in (0,1,(p-1)//2):
            chi=np.zeros(p,dtype=complex)
            chi[el]=np.exp(2j*np.pi*((exponent*np.arange(p-1))%(p-1))/(p-1))
            if exponent==(p-1)//2:
                chi[el]=1-2*(np.arange(p-1)%2)
            order=(p-1)//gcd(exponent,p-1)
            for h,(name,F) in enumerate(instances.items()):
                K=chi[F]
                # For the principal character, center at its empirical mean,
                # except in the cubic case where we test the theorem's 1/2.
                # Quadratic biquad is a support indicator too.
                c=0.0
                if order==1 or (name=='biquad' and order==2):
                    c=0.5 if name=='cubic' else float(K.real.mean())
                R=K-c
                naive=0.0
                kind='constant' if c else 'none'
                if name=='biquad' and order in (1,2):
                    naive=np.linalg.svd(R,compute_uv=False)[0]/sqrt(p)
                    sq=np.zeros(p,bool)
                    sq[(el*el)%p]=True
                    ns=~sq
                    ns[0]=False
                    assert np.all(K[:,ns].real.sum(axis=0)==(p-1)//2)
                    assert np.all(K[:,sq].real.sum(axis=0)<=2)
                    x=np.arange(p)[:,None]
                    assert np.array_equal(K[:,ns].real,sq[(x*x-4*np.flatnonzero(ns))%p])
                    c=0.5
                    kind='nonsquare_columns'
                    R=K-c*ns[None,:]
                key=f'{name}_p{p}_o{order}'
                s=np.linalg.svd(K,compute_uv=False)
                z=np.linalg.svd(R,compute_uv=False) if c else s
                for Z,H in [(s,K),(z,R)]:
                    assert abs(np.dot(Z,Z)-np.vdot(H,H).real)<1.e-7*p
                arrays[key+'_raw']=s
                arrays[key+'_residual']=z
                rng=np.random.default_rng([SEED,p,exponent,h])
                ratio,A,B=sparse_probe(R,rng)
                arrays[key+'_A']=A
                arrays[key+'_B']=B
                rows.append(dict(kernel=name,p=p,g=g,exponent=exponent,order=order,
                                 D_kind=kind,D_scale=c,naive_biquad=naive,
                                 rank_D=int(c!=0),raw=s[0]/sqrt(p),
                                 residual=z[0]/sqrt(p),after_opt_rank1=s[1]/sqrt(p),
                                 after_opt_rank3=s[3]/sqrt(p),
                                 support=len(A),local_probe=ratio,
                                 lower=max(z[0]/sqrt(p),ratio)))
        print('finished',p,'instances',len(rows),flush=True)
        save('spectra_06.csv',rows)
        np.savez_compressed(OUT/'spectra_06.npz',**arrays)
    for name in instances:
        for mode in ['principal','quadratic','primitive']:
            group=[r for r in rows if r['kernel']==name and
                   r['order']=={'principal':1,'quadratic':2,'primitive':r['p']-1}[mode]]
            print(name,mode,'global peak',max(r['residual'] for r in group),
                  'local lower peak/p/m',max((r['lower'],r['p'],r['support']) for r in group))
    return rows

if __name__=='__main__':
    print('python',sys.version.split()[0],'flint',flint.__version__,'arb_bits',ctx.prec,
          'numpy',np.__version__,'sympy',sp.__version__,'seed',SEED)
    fields()
    spectra()
