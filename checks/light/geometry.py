"""Static round sources. Exact geometry only. No quantum capacity optimized."""
from pathlib import Path
import hashlib, json
import sympy as s
here=Path(__file__).resolve()
p=here.with_name('pulses.json')
inputs=json.loads(p.read_text())
for item in [p,here]:
    print(item.name,hashlib.sha256(item.read_bytes()).hexdigest())
print("sympy",s.__version__)
R,g,r,z,u,D=s.symbols("R g r z u D",positive=True)
one=s.integrate(2*s.pi*r*(2*s.sqrt(R**2-r**2)),(r,0,R))
if s.simplify(one-4*s.pi*R**3/3)!=0: raise ValueError("one ball")
# Integrate common length along a ray, using h = sqrt(R**2-r**2).
h=s.symbols('h',positive=True)
chords=s.integrate(2*s.pi*h*(2*h-g),(h,g/2,R))
# The overlap of swept volumes is exactly two caps of endpoint balls.
caps=2*s.integrate(s.pi*(R**2-z**2),(z,g/2,R))
def verify(a,b):
    if s.simplify(a-b)!=0:
        raise ValueError((a,b))
verify(chords,caps)
verify(chords,s.pi/12*(4*R+g)*(2*R-g)**2)
print("two-window overlap for 0 <= c gap <= 2 R, g=c gap:",s.factor(caps))
n=0
for rad in map(s.Rational,inputs['radii']):
    for gap in map(s.Rational,inputs['gap_over_radius']):
        a=chords.subs({R:rad,g:gap*rad}) if gap<=2 else s.S.Zero
        b=2*s.integrate(s.pi*(rad**2-z**2),(z,min(rad,gap*rad/2),rad))
        verify(a,b)
        if not 0<=a<=4*s.pi*rad**3/3: raise ValueError("invalid overlap")
        n+=1
print("pulse checks",n,"overlap at gap R/c in ball volumes",s.simplify((chords/one).subs(g,R)))
# Two equal disjoint balls centered D apart, simultaneous duration T.
# The ENDPOINT volumes require a finite T. Here check only the coefficient
# of c T at long duration. Average projected disk overlap over directions.
# D sin(theta) is projected separation. For D >= 2R, lens nonzero only
# over two polar caps. Scaling R=1, evaluate the average overlap
# also after reversing the integrations.
import math
from scipy.integrate import quad
for d in map(s.Rational,inputs['center_separation_over_radius']):
    d=float(d)
    # u = cos(theta), cap bound. x = projected separation/(2R).
    def lens(u):
        x=min(1., d/2*math.sqrt(max(0.,1-u*u)))
        return 2*(math.acos(x)-x*math.sqrt(1-x*x))
    a=quad(lens,math.sqrt(1-4/d**2),1,epsabs=1e-12,epsrel=1e-11)[0]
    # alternative: express a disk intersection as an integral of its
    # derivative over separation, then integrate the cap probability first
    b=quad(lambda v: math.sqrt(max(0,4-v*v))*(1-math.sqrt(max(0,1-(v/d)**2))),0,2,
           epsabs=1e-12,epsrel=1e-11)[0]
    if abs(a-b)>1e-10: raise ValueError((a,b))
    print("station spacing/R",d,"long-time union / sum",format(1-a/(2*math.pi),".9f"),
          "entropy vs one at same energy",format((2-a/math.pi)**0.25,'.9f'))
