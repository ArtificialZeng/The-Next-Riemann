"""Exploratory floating search only; no assertion that roots are nearest or certified."""
import numpy as np
from scipy.special import iv
from scipy.optimize import root
import warnings
warnings.filterwarnings("ignore", category=RuntimeWarning)
def Z(n,z,L=18):
    inds=np.arange(n)[:,None]-np.arange(n)[None,:]
    return sum(np.linalg.det(iv(inds+k,n*z)) for k in range(-L,L+1))
print("Floating candidate roots of shifted Bessel determinant sum; no exhaustive search/certification.")
for n in range(2,9):
    roots=[]
    for x in [-.5,0,.5]:
      for y in [.6,1,1.4,1.8]:
        def f(v):
            z=v[0]+1j*v[1]; val=Z(n,z)
            return [val.real,val.imag]
        rr=root(f,[x,y],tol=1e-10)
        z=complex(*rr.x)
        if rr.success and abs(Z(n,z))<1e-7 and abs(z)<3 and z.imag>0 and all(abs(z-w)>1e-6 for w in roots): roots.append(z)
    roots.sort(key=abs)
    for z in roots[:3]:
        print(f"N={n}: z={z.real:+.9f}{z.imag:+.9f}i; |Z_L18|={abs(Z(n,z)):.3g}; |Z_L24|={abs(Z(n,z,24)):.3g}")
