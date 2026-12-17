"""Run with Python 3, NumPy, SciPy and SymPy. No random sampling or external data."""
import sys
from fractions import Fraction as Q
from math import pi, cos, sin, exp, sqrt, log
import numpy as np
import sympy as sym
import scipy
from scipy.integrate import solve_ivp, dblquad
from scipy.optimize import brentq

print(sys.version.split()[0], "numpy", np.__version__, "scipy", scipy.__version__, "sympy", sym.__version__)
X,Y,D=sym.symbols("X Y D")
F=1-2*X
P=(2-3*X+Y)/sym.sqrt(F)
Z=(X+Y)/F
dP=sym.diff(P,X)*(D-X)+sym.diff(P,Y)*(D-Y-(D+Y)*Z)
assert sym.simplify(dP+sym.sqrt(F)*Z*(Z-1)+2*Y/sym.sqrt(F))==0
assert sym.simplify(dP-sym.sqrt(F)*(1/F-1-Z**2-Z))==0
assert sym.factor(Z-1+3*dP/P+2*(Z-1)**2/(Z+2)+6*Y/(sym.sqrt(F)*P))==0
print("exact: three static spherical derivative identities verified")
k, x = Q(5, 4), Q(1025, 1024)
bounds = [(Q(4,1024)+Q(3,20),Q(1,5)), (16*k*k*(x+k*k*x*x),65),
          (Q(65,1024),Q(1,10)), (4*65*512,365**2)]
for a,b in bounds:
    assert a < b
    print("exact:", a, "<", b)

d, e0, L = Q(1,4096), Q(1,10**6), Q(1,10**4)
assert 2*d/(1-d)<=Q(1,1024) and 3*d/(1-3*d)<=Q(1,1024)
assert 65*k*e0<L
M=k*L**2/(4*(1-3*d))
assert d>M and k*L**2<(d-M)**2
print("exact: gap proof has upper arm limit",65*k*e0,"and squared comparison slack",(d-M)**2-k*L**2)
rho, ru, rv, w, T = sym.symbols("r r_u r_v w T_uv", real=True)
chi=1+4*ru*rv/w
ruv=-w*chi/(4*rho)+4*sym.pi*rho*T
assert sym.expand(2*rho*ruv+2*ru*rv+w/2-8*sym.pi*rho**2*T)==0
assert sym.simplify(-4*(rv*ru+rho*ruv)-w+16*sym.pi*rho**2*T)==0
print("exact: mixed radius and transverse cone identities checked algebraically")
ell,pu,pv,wv=sym.symbols("L p_u p_v w_v", nonzero=True)
ham=-2*pu*pv/w+ell**2/(2*rho**2)
shell={pu:w*ell**2/(4*pv*rho**2)}
pvdot=-(sym.diff(ham,w)*wv+sym.diff(ham,rho)*rv)
assert sym.simplify((pvdot/(pv*sym.diff(ham,pv))).subs(shell)-wv/w+2*rv/rho)==0
assert sym.simplify((sym.diff(ham,pu)/sym.diff(ham,pv)).subs(shell)-4*rho**2*(pv/ell)**2/w)==0
cross=w*chi/(2*rho**2)-16*sym.pi*T-2*ruv/rho+2*ru*rv/rho**2
assert sym.simplify(cross-w*(3*chi-1)/(2*rho**2)+24*sym.pi*T)==0
Tuu,wu=sym.symbols("T_uu w_u")
ruu=ru*wu/w-4*sym.pi*rho*Tuu
mass=rho*chi/2
mu=sum(sym.diff(mass,i)*j for i,j in [(rho,ru),(ru,ruu),(rv,ruv),(w,wu)])
assert sym.simplify(mu-8*sym.pi*rho**2*(T*ru-Tuu*rv)/w)==0
print("exact: two Hamilton equations, logarithmic curvature and mass flux verified")
# A concrete bootstrap for compactness <= 7/10. exp(2/delta) < 3**7.
delta, gamma, eps = Q(3,10), Q(10,3), Q(1,100000)
C=3**7
B=32/(delta*(gamma-2))
assert 2/delta<7 and gamma==1/delta and 1/(gamma-3)>2
assert 2*C*B*eps**2<Q(1,2) and B*eps**2/(delta*(2*gamma-4))<Q(1,4)
assert (8*C*eps)**2<delta and eps**2<delta
print("exact: cone bootstrap delta",delta,"gamma",gamma,"epsilon",eps,"overlap power",1+1/(gamma-3))
for t in (Q(1,10),Q(1,7),Q(2,5)):
    acc=t*(1-2*t)/2
    assert t==(1-2*acc/t)/2 and 1+acc/t**2==1/(2*t)
    eta=t*t/2
    assert 1-2*acc/(t-eta/2)>=t
    print("exact: Vaidya slope",t,"accretion",acc,"compactness",1-2*t,"affine exponent",1/(2*t))
q,g=sym.symbols("q gamma",positive=True)
profile=q**(3-g)*(1+2*(1-q**(g-2))/(g-2))
assert sym.simplify(profile-(g*q**(3-g)-2*q)/(g-2))==0
assert sym.integrate(q**(-4),(q,Q(1,100),1))==333333
assert sym.integrate(q**(-1),(q,Q(1,100),1))==sym.log(100)
print("exact: power profile and T=100 cutoff lower bounds 333333 and log(100)")

assert sym.simplify(w*chi/(2*rho**2)-16*sym.pi*T+4*(ruv/rho-ru*rv/rho**2)-w*(3*(1-chi)-1)/(2*rho**2))==0
assert Q(1,1- Q(4,5))-Q(10,3)==Q(5,3)
assert Q(1,1- Q(1,2))-Q(10,3)==-Q(4,3)
print("exact: pressure cancellation and layer coefficients")
p,F0=sym.symbols("p F0", positive=True)
assert sym.expand((p-4)*(p+1)*F0+2*(3*F0-1)-((p-1)*(p-2)*F0-2))==0
assert 2/(Q(7,2)*Q(9,2))==Q(8,63)
assert 2/(Q(13,4)*Q(17,4))==Q(32,221)>Q(1,7)
assert 2/(Q(10,3)*Q(13,3))==Q(9,65)<Q(1,7)
assert Q(3,2)*Q(1,9)-2*Q(2,3)/Q(13,2)==-Q(1,26)
assert Q(2,3)*Q(8,9)==Q(16,27)<Q(11,18)
print("exact: moment identity and critical compactness 55/63, old bracket at 8/9 equals -1/26")
p,N=Q(109,20),100
for lower,pressure in [(Q(1,9),Q(2,3)),(Q(1,10),Q(1,3))]:
    slope=1-pressure
    s0=1-lower
    assert (6/slope).denominator==1 and p+1>6 and 2<p-2<Q(7,2)
    majorant=sum(s0**i/(p+1+slope*i) for i in range(N))
    majorant+=s0**N/(lower*(p+1+slope*N))
    majorant+=3/(p+1)*(2/(3*s0))**int(6/slope)
    margin=p-4-2*(1-3*lower)*majorant
    assert margin>Q(3,100)
    print("exact: compactness",s0,"pressure ratio cap",pressure,"moment margin > 3/100, rounded",float(margin))
y=sym.symbols("y", positive=True)
tan=q/y
dt=1-q
r_out=(1+tan**2*dt**2)/(1+tan**2*dt)
ratio=tan**2*(1+tan**2*dt**2)/(1+tan**2*dt)**2
y_out=y*ratio
det=sym.Matrix([r_out,y_out]).jacobian([q,y]).det()
assert sym.factor(det*ratio+ratio**3)==0
assert sym.factor((ratio-1)*(1+tan**2*dt)**2*y**2+y**2-q**2*(2*q-1))==0
assert sym.integrate(q**2*(2*q-1),(q,Q(1,2),1))==Q(17,96)
print("exact: flat boundary Jacobian, unit ratio region, and overlap 17*pi**2/12")

def flat_boundary(u,q):
    # u=y/(q+y) compactifies the angular cotangent fiber.
    a=(1-u)/u
    w_ratio=(1+a*a*(1-q))**2/(a*a*(1+a*a*(1-q)**2))
    return 8*pi*pi*q*q*u/((1-u)*(1+w_ratio))**3

def flat(t,z):
    b2=t*(1-z*z)
    W=2*sum(a*a/(a*a+b2) for a in (1-z,1+z))
    return 8*pi*pi*(1-z*z)/W**3

def cylinder(t,v):
    # -log(r0/R)=(1-v)t. Resolve the boundary layer as v tends to 1.
    a,b=1+v,1-v
    return (128*pi*pi/3)*b*exp(-3*t)/(b+a*exp(-t*(1-b/a)))**3

def flat_strip(z,r):
    a=r*z
    impact=2*r*a/(1+a*a)
    d=2*(1+(1-r)*a*a)/(1+a*a)
    r_out=(d*d+impact*impact)/(2*d)
    z_out=d/(r_out*impact)
    return 8*pi*pi/(z+z_out)**3

for func,end in [(flat,1.),(flat_strip,np.inf),(flat_boundary,1.),(cylinder,np.inf)]:
    val,err=dblquad(func,0.,1.,lambda v:0.,lambda v:end,
                    epsabs=2.e-9,epsrel=2.e-9)
    print(func.__name__, "numerical I %.10f, quadrature estimate %.3g"%(val,err))
    if func==flat:
        assert pi*pi/12 < val < 2*pi*pi/3
        baseline=val
    if func in (flat_strip,flat_boundary):
        assert abs(val-baseline)<1.e-8
        assert 17*pi*pi/96<val<17*pi*pi/12

I=np.eye(2)
def propagate(A,n,side):
    def rhs(u,Y):
        th=2*pi*n*u
        H=A*np.array([[cos(th),sin(th)],[sin(th),-cos(th)]])
        J,P=Y.reshape(2,2,2)
        return np.stack([P,H@J]).ravel()
    return solve_ivp(rhs,(side,1-side),np.stack([0*I,(1-2*side)*I]).ravel(),
                     dense_output=True,method="DOP853",rtol=1.e-11,atol=1.e-13).sol

def endslope(A,n):
    J,P=propagate(A,n,0)(1.).reshape(2,2,2)
    return np.trace(P@np.linalg.inv(J))

def normalized(sol,grid):
    J,P=sol(grid).T.reshape(-1,2,2,2).transpose(1,0,2,3)
    R=np.linalg.inv(sol(.5).reshape(2,2,2)[0])
    return J@R,P@R

def test(A,n):
    grid=np.linspace(0.,1.,1001)
    left,right=(propagate(A,n,i) for i in (0,1))
    L,Lp=normalized(left,grid)
    R,Rp=normalized(right,grid)
    F,Fp=L+R,Lp+Rp
    assert np.min(np.linalg.det(L[1:]))>0 and np.min(np.linalg.det(R[:-1]))>0
    th0=np.trace(Lp[1:]@np.linalg.inv(L[1:]),axis1=1,axis2=2)
    th1=-np.trace(Rp[:-1]@np.linalg.inv(R[:-1]),axis1=1,axis2=2)
    assert min(th0.min(),th1.min())>=-1.e-8
    M=F.transpose(0,2,1)@Fp
    twist=np.max(abs(M-M.transpose(0,2,1)))
    assert twist<1.e-8
    sv=np.linalg.svd(F,compute_uv=False)
    assert sv.min()>exp(-5*sqrt(2)) and sv.max()<2*exp(5*sqrt(2))
    # Independent Gaussian integration of the reduction of order identity.
    nodes,weights=np.polynomial.legendre.leggauss(128)
    def integral(u,side):
        s=left if side==1 else right
        q=(u+side)/2+nodes*abs(u-side)/2
        J,_=normalized(s,q)
        Y=np.linalg.inv(J)
        return np.einsum("i,ijk->jk",weights,Y@Y.transpose(0,2,1))*abs(u-side)/2
    err=0.
    for j in [33,211,466,551,763,950]:
        side=int(j>500)
        T,O=(L,R) if side==0 else (R,L)
        pred=O[j]@integral(grid[j],side)@np.linalg.inv(integral(.5,side))
        err=max(err,np.max(abs(pred-T[j])))
    assert err<1.e-8
    print("n=%d A=%.7f min_exp=%.4g singular=[%.5g,%.5g] twist=%.2g reduction=%.2g"%
          (n,A,min(th0.min(),th1.min()),sv.min(),sv.max(),twist,err))

for n in [0,1,3,9]:
    upper=1.
    while endslope(upper,n)>0:
        upper*=1.15
        assert upper<1000.
    first=brentq(lambda a:endslope(a,n),0,upper)
    for fraction in (.5,.99999):
        test(fraction*first,n)
print("All checks passed. The ODE and quadrature tests are numerical only.")
