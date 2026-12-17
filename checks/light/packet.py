"""Two exact computations of a compact test profile. Geometry and entropy bound checked separately."""
from pathlib import Path
from fractions import Fraction
from math import comb, log, sqrt, erfc, pi
import hashlib,json
import sympy as s
f=Path(__file__).resolve()
p=f.with_name("packet.json")
for a in (f,p):
    print(a.name,hashlib.sha256(a.read_bytes()).hexdigest())
v=json.loads(p.read_text())
m=v['m']
if m<3 or not isinstance(m,int): raise ValueError
# Radial integrals of |gradient|^2 and |Laplacian|^2 for (1-r^2)^m.
r=s.symbols('r')
u=(1-r**2)**m
first=s.integrate(r**2*s.diff(u,r)**2,(r,0,1))
second=s.integrate(r**2*(s.diff(u,r,2)+2*s.diff(u,r)/r)**2,(r,0,1))
# Independent polynomial integration via spherical Hessian norm.
c={2*j: (-1)**j*comb(m,j) for j in range(1,m+1)}
def integral(hessian):
    return sum(Fraction(a*b*i*j*((i-1)*(j-1)+2 if hessian else 1),
                        i+j-1 if hessian else i+j+1)
               for i,a in c.items() for j,b in c.items())
if first!=integral(False) or second!=integral(True) or second/first>=v['limit']:
    raise ArithmeticError("profile or constant")
print("radial",first,second,second/first)
p_err=erfc(1/sqrt(2))/2
b=log(2)+p_err*log(p_err)+(1-p_err)*log(1-p_err)
c=b*(2/5)**.75
print("diagnostics only: p, nats per bit, coefficient of the packing bound",p_err,b,c)
print("one epoch at cT = 2R, packing lower coefficient / conjectured coefficient",
      c/(4/3*(pi*pi/15)**.25)/(4*pi/3+2*pi)**.25)
