"""Floating point regression only. See finite-obstruction.md for the proof."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from scipy.optimize import brentq
from scipy.special import xlogy
from verify_04 import h,dist,entropy,dag,SEED
rng=np.random.default_rng(SEED+2)
worst={}
def le(k,x):
    value=float(np.max(x))
    worst[k]=max(value,worst.get(k,-np.inf))
    assert value<1e-8, (k,value)
def kl(p,q):
    return (xlogy(p,p/q)+xlogy(1-p,(1-p)/(1-q)))/np.log(2)
for p in np.linspace(.00002,.49998,501):
    d=brentq(lambda x:h(x)+h(p)-1,0.,.5,xtol=1e-15)
    a=1-2*p
    t0=(np.sqrt(1-p)-np.sqrt(p))/(np.sqrt(1-p)+np.sqrt(p))
    z=np.geomspace(1e-15,t0*t0,400)
    t=np.linspace(t0,a,400)
    le("identity",abs(2*kl(p,(1-t0)/2)-1+h(p)+np.log2(1+t0*t0)))
    le("small",1-h(p)-np.log2(1+z)+d*np.log2(z))
    le("left derivative",d-t0*t0/(1+t0*t0))
    le("middle",2*kl(p,(1-t)/2)+2*d*np.log2(t))
    le("large",d*np.log2(np.linspace(a*a,1,400)))
print("critical pairs",501)
for _ in range(150):
    b=int(rng.integers(2,7))
    m=int(rng.integers(4,min(32,2**b)+1))
    D=dist(rng.choice(2**b,size=m,replace=False))
    P=rng.dirichlet(np.full(m,1.5))
    u=np.exp(rng.uniform(-3,3,m))
    V=rng.normal(size=(m,4))+1j*rng.normal(size=(m,4))
    V[:4]=np.eye(4)
    V/=np.linalg.norm(V,axis=1,keepdims=True)
    R=(V@dag(V))*np.sqrt(np.outer(P,P))
    def Z(z): return (np.outer(u,u)*abs(R)**2*z**D).sum()
    p,q=rng.uniform(.025,.475,2)
    t=1-2*q
    z=rng.random()*t*t
    A=R*t**D
    T=R*(1-2*p)**D
    l,E=np.linalg.eigh(A)
    assert l.min()>0
    S=entropy(np.linalg.eigvalsh(T))
    rel=-S-(np.log2(l)*np.diag(dag(E)@T@E).real).sum()
    le("pinching",2*P@np.log2(u)-np.log2(Z(t*t))-S-2*rel)
    le("data processing",rel-b*kl(p,q))
    le("kernel",b*(np.log2(1+z)-np.log2(1+t*t))+np.log2(Z(t*t))-np.log2(Z(z)))
print("complex matrix cases",150)
print("worst signed errors",worst)
