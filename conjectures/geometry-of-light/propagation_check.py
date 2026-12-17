"""Selected identities from collar.md, collar-models.md and winding.md."""
import math
import sympy as sp
from scipy.integrate import quad

q = sp.Rational
g, v, u, j, c, r, m, x, h, l = sp.symbols("g v u j c r m x h l", positive=True)
a = sp.Function("a")(v)
ap = sp.diff(a, v)
R = a - u/(2*ap)
d = v*u/a**2
assert sp.simplify(R/a - (1-d/(2*(v*ap/a)))) == 0
assert sp.simplify(v*R.diff(v)/R-v*ap/a -
                   v*u/(2*R)*(a.diff(v,2)/ap**2+1/a)) == 0
assert sp.simplify(2*R.diff(u)/R + 1/(ap*R)) == 0
assert sp.integrate(v**2,(v,0,1)) == q(1,3)
print("Collar model: normalized radius, expansion error, transverse derivative, flat area")

lam = q(5,4)
f = 1-2*g+lam*g*(1-g)+1/(4*lam)
assert sp.expand(f-lam*(1-g)+(5*g-1)**2/20) == 0
critical = (16+2*sp.sqrt(11))/53
assert sp.simplify(53*critical**2-32*critical+4) == 0
assert critical > q(2,5)
assert sp.expand((7*g-2)**2-4*g*(1-g)) == 53*g**2-32*g+4
integrand = (j**2*l**3/2)/(v*l**2/(2*j)+c)**3
primitive = -j**4/v**2*(1/(v*l**2/(2*j)+c)-c/(2*(v*l**2/(2*j)+c)**2))
assert sp.simplify(primitive.diff(l)-integrand) == 0
assert sp.limit(primitive,l,sp.oo) == 0
assert sp.simplify(primitive.subs(l,0)+j**4/(2*c*v**2)) == 0
print("Collar test: square completion, threshold equation, near-ray integral")

F = 1-2*m/r
B = (r-3*m)/r**2
assert sp.simplify(B.diff(r)-(6*m-r)/r**3) == 0
assert sp.simplify((2*sp.log(r/(3*m))-sp.log(3*F)).diff(r)-2*B/F) == 0
assert B.subs(r,3*m) == 0 and sp.simplify(2*B.subs(r,6*m)-1/(6*m)) == 0
D = (x-2)/x**3
assert sp.cancel(D.subs(x,3)-D-(x-3)**2*(x+6)/(27*x**3)) == 0
assert sp.cancel(9*D.subs(x,3/(h+1))-(q(1,3)-h**2-2*h**3/3)) == 0
print("Winding: primitive, boundary term, signed integral derivative, orbit identities")

for waist in (7, 12, 60, 120):
    def T(z):
        return waist-z+2*math.log((waist-2)/(z-2))

    def density(z):
        return 2*T(z)*(6-z)/z**3

    expected = 2*math.log(waist/3)-math.log(3*(1-2/waist))
    positive = T(6)/6+math.log(2)
    for upper, target in [(waist, expected), (6, positive)]:
        value, err = quad(density, 3, upper, epsabs=1e-11, epsrel=1e-12)
        assert abs(value-target) < 1e-9 and err < 1e-9
print("Winding: signed and positive quadrature agree within 1e-9 for R/m = 7,12,60,120")
print("These tests cover local identities and numerical examples only.")
