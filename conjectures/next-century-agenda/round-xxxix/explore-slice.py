"""Exploratory floating Gauss--Legendre integration, not interval certification."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from math import pi
tau,l,m,t=.15,1.,.3,.5
def calc(a,K=100):
    p,w=leggauss(K)
    end=pi/a if a else 10.
    p,w=p*end,w*end
    p1,p2=p[:,None],p[None,:]
    if a:
        n=round(l/a); assert abs(n*a-l)<1e-10
        def seg(p):return a*sum(np.exp(1j*a*p*(j+.5)) for j in range(n))
        J1=seg(p1)*(1-np.exp(1j*p2*l))
        J2=seg(p2)*(np.exp(1j*p1*l)-1)
        ph=lambda p:2*np.sin(a*p/2)/a
    else:
        def seg(p):return l*np.exp(1j*p*l/2)*np.sinc(p*l/(2*pi))
        J1=seg(p1)*(1-np.exp(1j*p2*l))
        J2=seg(p2)*(np.exp(1j*p1*l)-1)
        ph=lambda p:p
    weight=(abs(J1)**2+abs(J2)**2)*(w[:,None]*w[None,:])
    out=np.zeros(2)
    for p3,w3 in zip(p,w):
        r2=ph(p1)**2+ph(p2)**2+ph(p3)**2
        om=np.sqrt(r2+m*m)
        E=2*np.arcsinh(a*om/2)/a if a else om
        pref=1/(om*np.sqrt(4+a*a*om*om)) if a else 1/(2*om)
        d=weight*w3*np.exp(-2*tau*r2)*pref/(2*pi)**3
        out[0]+=np.sum(d);out[1]+=np.sum(d*np.exp(-E*t))
    return out
print("Exploratory 3D quadrature: tau=.15, square side=1, mass=.3, t=.5; V(0), V(t)")
for a in [.5,.25,.125,0.]:
    x=calc(a,100);y=calc(a,140)
    print(f"a={a:5g} K100={x} K140={y}; scaled leading coefficient at g=1: {y[1]**2/2:.10g}")
