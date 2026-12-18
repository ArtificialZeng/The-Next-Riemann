"""Reconstruct two reported witnesses and certify the Rayleigh quotients.
No floating singular vectors are needed. Saved supports are part of the input.
"""
from flint import ctx, arb, acb
from pathlib import Path
import numpy as np
ctx.prec=192
base=Path(__file__).resolve().parent
p=1009
# A separate primitive-root check by enumeration and an independent root loop.
log={pow(11,j,p):j for j in range(p-1)}
assert len(log)==p-1
chi={t:acb(0,arb.pi()*2*j/(p-1)).exp() for t,j in log.items()}

def kernel(x,y,kind):
    x,y=int(x),int(y)
    if kind=='cubic':
        W=[z for z in range(p) if (z**3+x*z+y)%p==0]
        return chi.get(W[0],acb(0)) if len(W)==1 else acb(0)
    z=(y*y-x**3-x-11)%p
    return acb((-1)**log[z]) if z else acb(0)

def mv(M,v):
    return [sum(a*b for a,b in zip(r,v)) for r in M]

def norm(v):
    return sum(abs(a)**2 for a in v).sqrt()

with np.load(base/'spectra_06.npz',allow_pickle=False) as z:
    for kind,order,threshold in [('elliptic',2,'5.1807'),('cubic',1008,'3.6526')]:
        k=f'{kind}_p{p}_o{order}'
        A,B=z[k+'_A'],z[k+'_B']
        m=len(A)
        assert len(set(A))==len(set(B))==len(B)==m and all(0<=a<p for a in [*A,*B])
        M=[[kernel(x,y,kind) for y in B] for x in A]
        H=[[a.conjugate() for a in row] for row in zip(*M)]
        v=[acb(int(i==0)) for i in range(m)]
        for _ in range(14):
            v=mv(H,mv(M,v))
        ratio=norm(mv(M,v))/(norm(v)*arb(m).sqrt())
        assert ratio>arb(threshold)
        print(kind,'m',m,'ratio',ratio)
        print("A",*A)
        print("B",*B)
