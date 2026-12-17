"""Reproduce selected local identities. No integration of an unknown spacetime."""
import sys
import sympy as s

print("Python", sys.version.split()[0], "SymPy", s.__version__)
q = s.Rational
count = 0


def zero(expr):
    global count
    reduced = s.factor(s.together(expr))
    if reduced != 0:
        raise AssertionError(reduced)
    count += 1


def require(expr):
    if not expr:
        raise AssertionError(expr)


F, D, P, J, m = s.symbols("F D P J m", real=True)
x = (1-F)/2
W, U, V = D-P, D+2*J+P, D-2*J+P
S = (1-3*F)*W/2 + 2*(D*P-J**2)
zero(F*(D-P)-x*(D+P)+2*J**2+2*(x-D)*P+S)
zero(U*V-W**2-4*(D*P-J**2))
for eps, A in [(1, U), (-1, V)]:
    zero((D-eps*J)**2-(J-eps*P)**2-W*(D+P-2*eps*J))
    for sig in (-1, 1):
        zero(D-sig*J+eps*(J-sig*P)-(W if sig == eps else A))
    product = -eps*S-2*J*(D+eps*J)+((m+1)*F-1+2*D)*(J+eps*P)
    zero(product+eps*((1-F*(1+m))*A+F*(m-2)*W)/2)
print("Polar momentum, both null directions, both weighted currents for symbolic m: passed")

z, c, u = s.symbols("z c u", real=True)
target = q(3, 2)
cosine = (1-c*F)/(1+c*F)
L = 1-z-target*F*(1+z)
R = V/F-3*W+target**2*F*U
zero(R-(U*V-W**2+(W-target*F*U)**2)/(F*U))
beam = {D: 1, J: z, P: z**2}
zero(R.subs(beam)-L**2/F)
zero(L-(1+target*F)*(cosine.subs(c, target)-z))
zero((V/F-c*W).subs(beam)-(1-z**2)*((1-z)/(F*(1+z))-c))
du = (1-u**2)*((3*F-1)/2-P+J*u)/F
dF = u*(1-F)+2*(J-u*D)
dlogE = (J*u**2-u*(x+P))/F
zero(u+dlogE-u*du/(1-u**2))
drift = 2*(c*(1-2*F)-1+V/F-c*W)/(1+c*F)
zero((-2*du/(1-u**2)-dF/F).subs(u, cosine)-drift)
turn = {c: target, F: q(1, 6)}
zero(cosine.subs(turn)-q(3, 5))
zero(drift.subs(beam).subs(z, cosine).subs(turn))
zero(dF.subs(beam).subs(z, u).subs(u, cosine).subs(turn)-q(1, 2))
print("Stress remainder, angular variance, energy, angular drift and equality event: passed")

lo, hi = q(149, 100), q(151, 100)
left, right = q(1, 8), q(1, 5)
speed = (cosine*(1-F)).subs({c: hi, F: right})
zero(speed-q(1396, 3255))
zero(right/speed-q(651, 1396))
require(2*(1-hi*(1-2*right))/(1+hi) > q(1, 15))
require(right/speed+15*(hi/lo-1) < q(7, 10))
require(2*(lo*q(5, 6)-1)/(1+hi/12) > q(2, 5))
require(2*(lo*(1-2*left)-1)/(1+hi*left) > q(1, 15))
corners = [2*abs(a*(1-2*b)-1) for a in (lo, hi) for b in (left, right)]
require(max(corners) < q(4, 15))
slope_error = 2/(right-left)*max(target/lo-1, hi/target-1)
zero(slope_error-q(80, 447))
require((1-slope_error)*speed-q(4, 15) > q(1, 15))
require(2*(1+slope_error) < 3)
print("Exact rational bounds for cone and single-ray clocks: passed")

# Orbital motion, first-turn determinant and moving threshold.
y, r, N = s.symbols("y r N", positive=True)
y0 = s.sqrt(F)*u/s.sqrt(1-u**2)
dy_phi = (3*F-1)/2+y0**2-(P-2*J*u+D*u**2)/(1-u**2)
zero((y0.diff(u)*du+y0.diff(F)*dF)*s.sqrt(F)/s.sqrt(1-u**2)-dy_phi)
B = s.sqrt(y**2+F)
zero((B+y)*(B-y)-F)
zero((y0**2).subs(u, cosine)-(1-c*F)**2/(4*c))
require((1-hi/12)**2/(4*hi) > q(7, 20)**2)
require(1/(4*lo) < q(41, 100)**2)
require(q(41, 100)**2-q(3, 8) < -q(1, 5))
require((q(41, 100)**2+q(1, 12))*q(3, 10)**2 < q(4, 25)**2)
pi_y = (P*B**2-2*J*y*B+D*y**2)/F
# Differential of theta at fixed y, after removing E/r^2.
det = -2*y*J/F + (D+P)*B/F + (1-F-2*D)/(2*B)-B
zero(B*det-((1-3*F)/2-y**2+pi_y))
Z = (x+P)/F
zero((Z-1)*F-(P+(1-3*F)/2))
K = (2-3*x+P)/s.sqrt(F)
zero(K-s.sqrt(F)*(Z+2))
zero((2-3*x)**2-3*F-(1-3*x)**2)
T = s.symbols("T")  # partial_t(J/F)
Pr = D-P-(D+P)*Z-r*s.sqrt(F)*T/N
Kr = s.diff(K, F)*(1-F-2*D)+s.diff(K, P)*Pr
zero(Kr+s.sqrt(F)*Z*(Z-1)+2*P/s.sqrt(F)+r*T/N)
zero(K**3*(Z-1)+3*K**2*Kr+3*K**2*r*T/N
     +K**3*(2*(Z-1)**2+6*P/F)/(Z+2))
h = s.symbols("h", positive=True)
zero(s.integrate((y+h)**-3, (y, 0, h))+s.integrate(y**-3, (y, h, s.oo))-q(7, 8)/h**2)
print("Orbit square, turn Jacobian, moving section, high-cost integral: passed")

# Independent flat test of the curvature integral for a nonradial trajectory.
ra, ah, vv = s.symbols("q a v", positive=True)
ug = 2*ra*ah**2*(vv-2*ra)/(2*ra+(1+ah**2)*(vv-2*ra))
elapsed = (vv+ug)/2-ra
zero(((vv-ug)/2)**2-ra**2-elapsed**2-2*ra*elapsed*(1-ah**2)/(1+ah**2))
exp_psi = vv**2/(vv**2+ah**2*(vv-2*ra)**2)
zero(s.diff(s.log(exp_psi), vv)-(2/vv-2/(vv-ug)))
zero(exp_psi.subs(vv, 2*ra)-1)
t0 = 1-ra
exit_q = (1+t0**2*ah**2)/(1+t0*ah**2)
cost_ratio = (1+t0*ah**2)**2/(ah**2*(1+t0**2*ah**2))
zero(1-ug.subs(vv, 2)/2-exit_q)
zero((ah/ra)**2*cost_ratio*(ra*exit_q)**2*exp_psi.subs(vv, 2)-1)
print("Flat trajectory, curvature primitive, endpoints and product: passed")

# Spatially flat radiation FLRW: conformal time (u+v)/2, scale factor equal
# to conformal time, 1 <= u <= v. The v coordinate is NOT affine at u=1.
u, v = s.symbols("u v", positive=True)
r, w = (v**2-u**2)/4, (v+u)**2/4
F, Y = 4*u*v/(v+u)**2, (v+u)**2/(2*u)
W = (v-u)**2/(v+u)**2
V, U = 2*W*u/v, 2*W*v/u
zero(F+4*r.diff(u)*r.diff(v)/w)
zero(Y+w/r.diff(u))
zero(Y.diff(u)*r/Y/r.diff(u)-U/F)
zero((F*Y).diff(u)*r/Y/r.diff(u)-(1-F-W))
zero(s.diff(s.log(r.diff(v)/w), v)*r/r.diff(v)+V/F)
for eps, a, b, name in [(1, U, W, "C"), (-1, W, V, "B")]:
    for m in (-1, 0, 2):
        den = r**m/F
        zero(s.diff(den*b*r.diff(v), u)-s.diff(den*a*r.diff(u), v)
             +eps*w*r**(m-1)*((1-(m+1)*F)*(U if eps == 1 else V)+(m-2)*F*W)/(4*F))
    y = s.factor(-a*r.diff(u)/(r*F))
    bulk = s.factor(-eps*w*((U if eps == 1 else V)-3*F*W)/(4*F*r**2))
    value = s.integrate(y, (u, 1, v))
    closed = (s.log((v+1)**2/(4*v)) if eps == 1
              else s.log(2*v/(v+1))-q(1, 2)+1/(2*v))
    zero(s.expand_log(value-closed, force=True))
    zero(value.diff(v)-(b*r.diff(v)/(r*F)).subs(u, 1)-s.integrate(bulk, (u, 1, v)))
    print("FLRW", name, "=", closed, "and differentiated integral: passed")
print("Algebraic equality checks:", count)
print("These checks do not verify the global conjecture or the geometric comparison arguments.")
