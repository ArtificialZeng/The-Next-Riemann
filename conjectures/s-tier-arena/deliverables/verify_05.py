"""Round 5. Deterministic exact checks, Arb and separately marked floating stress tests."""
import sys
import csv
import math
import numpy as np
import flint
from flint import arb, acb, ctx
from pathlib import Path
from fractions import Fraction
from itertools import combinations

ctx.prec=160
OUT=Path(__file__).resolve().parent

def prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

def gen(p):
    factors=[d for d in range(2,p) if (p-1)%d==0 and prime(d)]
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in factors))

def certificate(p):
    # Normalized projections of e_1, additive wave 1, and normalized Legendre.
    # Index vector by x=1,...,p-1. Certify three masses directly with balls.
    n=p-1
    a=(arb(1)-arb(1)/n).sqrt()
    b=(arb(p)-1-arb(1)/n).sqrt()
    c=arb(n).sqrt()
    root=acb(0,-2*arb.pi()/p)
    norms=arb(0)
    t0=t1=t2=acb(0)
    for x in range(1,p):
        w=(root*x).exp()
        chi=1 if pow(x,n//2,p)==1 else -1
        z=(int(x==1)-arb(1)/n)/a+(w+arb(1)/n)/b+chi/c
        norms+=z.real**2+z.imag**2
        if x==1:
            t0=z
        t1+=z*w.conjugate()
        t2+=z*chi
    probs=[(t.real**2+t.imag**2)/norms/m for t,m in zip((t0,t1,t2),(1,p,n))]
    assert all(q>arb(1)/6 for q in probs)
    low=p*p*math.prod(q**2 for q in probs)
    assert low>p*p*arb(1)/(6**6)
    return [float(q.mid()) for q in probs+[low]]

def sweeps(p):
    n=p-1
    g=gen(p)
    order=np.array([pow(g,j,p) for j in range(n)])-1
    inv=np.argsort(order)
    def trans(x):
        z=np.zeros((len(x),p),complex)
        z[:,1:]=x
        return (x,np.fft.ifft(z,norm="ortho")[:,1:],np.fft.fft(x[:,order],norm="ortho")[:,1:])
    def adj(t):
        f=np.zeros((len(t[0]),p),complex)
        f[:,1:]=t[1]
        w=f[:,:-1].copy()
        w[:]=0
        w[:,1:]=t[2]
        return t[0]+np.fft.fft(f,norm="ortho")[:,1:]+np.fft.ifft(w,norm="ortho")[:,inv]
    def center(x):
        return x-x.mean(axis=1)[:,None]
    def norm(x):
        return np.sqrt(np.sum(abs(x)**2,axis=1))
    def normal(x):
        x=center(x)
        return x/norm(x)[:,None]
    def dot(x,y):
        return (x.conj()*y).sum(axis=1).real
    def score(x,r,grad=True):
        T=trans(x)
        P=[abs(t)**2 for t in T]
        if r==1:
            V=[np.log(np.maximum(w,1e-280)) for w in P]
            f=-sum((w*v).sum(axis=1) for w,v in zip(P,V))
            if grad:
                z=-2*adj([(v+1)*t for v,t in zip(V,T)])
        else:
            V=[(w*w).sum(axis=1) for w in P]
            f=-sum(np.log(v) for v in V)
            if grad:
                z=-4*adj([t*w/v[:,None] for w,v,t in zip(P,V,T)])
        if not grad:
            return f
        z=center(z)
        return f,z-dot(x,z)[:,None]*x
    j=np.arange(1,p)
    chi=np.array([1 if pow(int(x),n//2,p)==1 else -1 for x in j])
    wave=np.exp(-2j*np.pi*j/p)
    u=normal(np.array([j==1,wave,chi],complex)).sum(axis=0)
    divisors=[i for i in range(2,n) if n%i==0]
    h=max(i for i in divisors if i<=math.isqrt(p))
    group=(inv%(n//h)==0)
    interval=(j<=math.isqrt(p))
    prodset=np.zeros(n)
    for x in j[group]:
        prodset[(x*j[interval])%p-1]=1
    smooth=np.fft.ifft(np.fft.fft(np.r_[0,interval])*np.fft.fft(np.r_[0,group])).real[1:]
    bohr=(np.cos(2*np.pi*j/p)>.6)&(np.cos(2*np.pi*j*math.isqrt(p)/p)>.6)
    pack=np.zeros(n,complex)
    t=np.arange(1,max(3,math.isqrt(h))+1)
    pack[t]=np.exp(1j*t*t/math.sqrt(n))
    pack[-t]=pack[t].conj()
    rng=np.random.default_rng(5*p+27)
    starts={"three":u,"product":prodset,"intersect":group&interval,"smoothed":smooth,
            "chirp":chi*np.exp(2j*np.pi*(j*j%p)/p),"bohr":bohr,
            "paired":np.fft.ifft(pack)[inv],"random":rng.normal(size=n)+1j*rng.normal(size=n)}
    X=normal(np.array(list(starts.values()),complex))
    assert np.max(abs(sum(np.sum(abs(z)**2,axis=1) for z in trans(X))-3))<1e-11
    ans=[]
    for r in [1,2]:
        x=X.copy()
        f,z=score(x,r)
        init=f.copy()
        # Finite difference on a generic complex tangent vector.
        y=center(rng.normal(size=x.shape)+1j*rng.normal(size=x.shape))
        y-=x*dot(y,x)[:,None]
        y/=norm(y)[:,None]
        deriv=(score(normal(x+1e-6*y),r,False)-score(normal(x-1e-6*y),r,False))/2e-6
        assert abs(deriv[-1]-dot(y,z)[-1])<1e-6
        step=np.full(len(x),.06)
        for iteration in range(65):
            # Independent projected gradients and adaptive accept/reject for each start.
            trial=normal(x-step[:,None]*z)
            v,g1=score(trial,r)
            ok=(v<=f-.0001*step*dot(z,z))
            step=np.where(ok,np.minimum(.22,1.2*step),step*.42)
            x[ok]=trial[ok]
            f[ok]=v[ok]
            z[ok]=g1[ok]
        assert (f<=init+1e-10).all() and np.max(abs(x.sum(axis=1)))<1e-10
        for i,name in enumerate(starts):
            ans.append([p,r,name,init[i]/np.log(2),f[i]/np.log(2),f[i]/np.log(p),norm(z)[i]])
    return ans

def energy(A,p):
    add=[0]*p
    mul=[0]*p
    for x in A:
        for y in A:
            add[(x+y)%p]+=1
            mul[x*y%p]+=1
    return sum(x*x for x in add),sum(x*x for x in mul)

def counterexamples():
    print("Python",sys.version.split()[0],"numpy",np.__version__,"python-flint",flint.__version__,"Arb bits",ctx.prec)
    print("Arb certified atom masses >1/6 and bound on p^2 times collision product. Printed midpoints only.")
    for p in (101,107,257,577,641,1153,1297,1601,2039,2053):
        print(p,*map(lambda x:f"{x:.8f}",certificate(p)))
    stats=[]
    cases=0
    grids=[]
    for p in range(101,2054):
        if not prime(p):
            continue
        g=gen(p)
        m=math.floor(p**(1/3))
        A=set(range(1,m+1))|{pow(g,j,p) for j in range(m)}
        a,b=energy(A,p)
        assert a*b*72>=m*len(A)**5
        for h in range(2,math.isqrt(p)+1):
            if (p-1)%h:
                continue
            H={pow(g,j*((p-1)//h),p) for j in range(h)}
            for L in range(1,math.isqrt(p)//h+1):
                A={i*x%p for i in range(1,L+1) for x in H}
                a,b=energy(A,p)
                assert len(A)%h==0 and b>=len(A)**2*h
                stats.append((Fraction(a*b,len(A)**5),p,h,L,len(A),a,b))
                cases+=1
        grids.append(p)
    print("integer product sets checks p count",len(grids),"pairs",cases,"max ratio and example",max(stats))
    with (OUT/'attacks_05.csv').open('w') as f:
        w=csv.writer(f)
        w.writerow(['p','r','seed','initial_bits','last_bits','ratio','gradient_norm'])
        for p in grids:
            rows=sweeps(p)
            w.writerows(rows)
            if p in (101,107,257,577,641,1153,1297,1601,2039,2053):
                a,b=[min((r for r in rows if r[1]==i),key=lambda r:r[4]) for i in (1,2)]
                print("floating",p,a[2],round(a[4],6),round(a[5],6),b[2],round(b[4],6),round(b[5],6),flush=True)
    print("seeded 65-step searches",len(grids)*16,"not global optima")

if __name__=="__main__":
    counterexamples()
