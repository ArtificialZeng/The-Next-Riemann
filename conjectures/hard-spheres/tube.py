"""Estimate f(x) without simulating any gas. Reuse common draws across x."""
import numpy as np
from math import sqrt,pi
rng=np.random.default_rng(20261218)
xs=np.array([.00001,.01,.02,.05,.1,.2,.5,1,2,10,1000.])
counts=np.zeros_like(xs)
n=1000000
for _ in range(n//10000):
    # g ~ N(0,2I), tilted by |g|. Rotate g to the +z direction.
    length=np.sqrt(2*rng.chisquare(4,size=10000))
    # gtilde | g = g/2 + N(0,3I/2). Orient radial disk sample along +x.
    h=rng.normal(size=(3,10000))*sqrt(1.5)
    h[2]+=length/2
    h2=(h*h).sum(axis=0)
    radial2=rng.random(10000)
    r=np.sqrt(radial2)
    z0=np.sqrt(1-radial2)
    delta=length*rng.random(10000)
    for j,x in enumerate(xs):
        # Sample a uniform point of D_x(g) on this parallel line.
        z=z0+x*delta
        time=np.clip((r*h[0]+z*h[2])/h2,0.,x)
        dist2=(r-time*h[0])**2+(time*h[1])**2+(z-time*h[2])**2
        counts[j]+=np.count_nonzero(dist2<=1.)
p=counts/n
f=(2-p)*4*sqrt(pi)
se=4*sqrt(pi)*np.sqrt(p*(1-p)/n)
print('x  f(x)  estimated_SE  intersection_fraction')
for x,y,e,z in zip(xs,f,se,p):
    print(f'{x:g} {y:.6f} {e:.6f} {z:.6f}')
print(f'limits {6*sqrt(pi):.6f} {8*sqrt(pi):.6f}')
assert abs(p[0]-.5)<.004 and p[-1]<.005
