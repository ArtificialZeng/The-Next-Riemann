"""Numerical checks supporting the response. These checks do not establish a kinetic limit."""
from scipy.special import roots_genlaguerre, roots_legendre
from scipy.optimize import brentq
import numpy as np
from pathlib import Path
from math import sqrt,pi,log
root=Path(__file__).resolve().parent
# |P|^2~Gamma(3/2,1), |R|^2/4~Gamma(3/2,1) before the |R| tilt.
x,f=roots_genlaguerre(160,.5)
# For |R| times expectations include sqrt(y) in the quadrature weight.
y,g=roots_genlaguerre(32,1.)
a,w=roots_legendre(9)
f=f/(sqrt(pi)/2)
g=2*g/(sqrt(pi)/2)
p=x[:,None,None]; r=y[None,:,None]; z=a[None,None,:]
v2=p+r+2*np.sqrt(p*r)*z
w2=p+r-2*np.sqrt(p*r)*z
B=[np.ones_like(v2),(v2-3)/sqrt(6)]
D=[np.ones_like(w2),(w2-3)/sqrt(6)]
weight=f[:,None,None]*g[None,:,None]*w[None,None,:]/2
m=np.array([[np.sum(weight*b*d) for d in D] for b in B])*2*pi
expect=np.array([[1,1/(2*sqrt(6))],[1/(2*sqrt(6)),-1/24]])
assert np.max(abs(m/(8*sqrt(pi))-expect))<1e-12
print("Rayleigh compression / (8 sqrt(pi))")
print(m/(8*sqrt(pi)))
print("lower",np.linalg.eigvalsh(m)[1],"upper",2*pi*sqrt(6))
# Homogeneous vs two spatial zones, each amplitude increasing.
def uniform(z):return 1/(1+z)
def mixed(z):
    r=min(z,1.)*.8
    return (uniform(z-r)+uniform(z+r))/2
def times(curve):
    return np.log([brentq(lambda z:curve(z)-q,0.,100.) for q in (.8,.5,.2)])
u,v=times(uniform),times(mixed)
assert np.all(v>u) and v[-1]-v[0]<u[-1]-u[0]
print('Jensen example: log-crossings and widths')
for x0 in [u,v]:print(x0,x0[-1]-x0[0])
# Contrast data. Any smaller asymptote can be joined monotonically to the last point.
lines=(root/'contrast.txt').read_text().splitlines()
delays=np.array([float(line.split()[2]) for line in lines if line.startswith('diff ')])
res=delays-.0387763
print('residual slopes conditional on target',np.log(res[:-1]/res[1:])/log(4))
q=(delays[1]-delays[2])/(delays[0]-delays[1])
print('three-point exact geometric fit: ratio, implied exponent, asymptote',q,-log(q)/log(4),delays[-1]-(delays[1]-delays[2])*q/(1-q))
