"""Exact check of coupled.md, starting from the stated double-null equations."""
from math import comb
import sys
import sympy as s

print(sys.version.split()[0], "sympy", s.__version__)
Q=s.Rational
r,w,X,F,Tuu,Tuv,Tvv=s.symbols("r w X F Tuu Tuv Tvv",positive=True)
ru=-X*w
rv=F/(4*X)
Y=1/X
P=16*s.pi*r**2*Tuv/w
H=4*s.pi*r**2*Tuu/(w*X)**2
K=64*s.pi*r**2*X**2*Tvv
chi=1-F
X_u=4*s.pi*r*Tuu/w
ruv=-w*chi/(4*r)+4*s.pi*r*Tuv
Ydot=r/ru*s.diff(Y,X)*X_u
def zero(value):
    assert s.factor(value)==0
zero(Ydot-H*Y)
Fdot=4*r*ruv/(ru*Y)-F*H
zero(Fdot-(chi-P-F*H))
# Derive F_v by differentiating -4 r_u r_v/w, using the v constraint.
wv=s.symbols("wv")
rvv=rv*wv/w-4*s.pi*r*Tvv
Fv=-4*(ruv*rv/w+ru*rvv/w-ru*rv*wv/w**2)
zero(Fv-Y/(4*r)*(F*(chi-P)-K))
zero(H*K-P**2-256*s.pi**2*r**4/w**2*(Tuu*Tvv-Tuv**2))
print("Exact: radial derivatives, fixed-u derivative, and stress determinant.")
delta=Q(3,25)
k=Q(7,500)
p=Q(549,100)
z,n=3,9
c=Q(39,10000)
x,b=s.symbols('x b',positive=True)
h=1-k/z*(1-x**z)
q=c*b**n*x**z
d=k*x**z/F
zero(s.diff(h.subs(x,delta/F),F)+d.subs(x,delta/F))
P,H,K=s.symbols("P H K")
B=(p-4)*F*h+2*(3*F-1)*b/(p+1)-d*(F*(1-F-P)-K)
bdot=(p+1)*(h-b)-H*b
xdot=-x*(1-F-P-F*H)/F
qdot=q.diff(b)*bdot+q.diff(x)*xdot
base=(p-4)*F*h-k*x**z*(1-F)+2*(3*F-1)*b/(p+1)+q*(n*(p+1)-p+z*(1-F)/F)-n*q/b*h*(p+1)
zero(B-(p+2*H)*q-qdot-base-d*K-(n-2-z)*q*H-(d*F-z*q/F)*P)
print("Exact: radial product derivative, pressure and pressure-free terms.")
assert n>z+2 and 0<k<z and 2<p-2<Q(7,2)
margin=4*k*delta*c*(n-2-z)-(z*c-k*delta)**2
assert margin==Q(11079,2500000000)
print("Pressure endpoint squared slack",margin)
A=s.expand(x*base.subs(F,delta/x))
def certificate(j):
    pol=s.Poly(A.subs(b,(j+b)/4),x,b)
    D,E=pol.degree_list()
    assert pol.domain==s.QQ
    values=[sum(t*Q(comb(i,r)*comb(l,u),comb(D,r)*comb(E,u))
                for (r,u),t in pol.terms() if i>=r and l>=u)
            for i in range(D+1) for l in range(E+1)]
    print("Strip",j,"degrees",(D,E),"coefficients",len(values),"minimum",min(values))
    return min(values)
minimum=min(certificate(i) for i in range(4))
assert minimum==Q(1289778641,1495296000000)
assert 1+1/(p-5)==Q(149,49)>3
print("Global lower bound for x B0", minimum)
print("Affine exponent",p-2,"overlap exponent",1+1/(p-5),"max compactness",1-delta)
print("The polynomial is certified on the entire square. The geometric proof needs separate review.")

# Stronger certificate. The same radial derivative formula, with a general q.
from fractions import Fraction as R
delta=Q(1,9)
k=Q(3,125)
h=1-k/3*(1-x**3)
q=x**2*b**7*(1467*b**2+118*b**2*x+x**2*(7854-13689*b+5668*b**2))/100000
d=k*x**3/F
L=b*q.diff(b)-2*q-x*q.diff(x)
T=d*F-x*q.diff(x)/F
base=(p-4)*F*h-k*x**3*(1-F)+2*(3*F-1)*b/(p+1)-p*q+x*q.diff(x)*(1-F)/F-(p+1)*q.diff(b)*(h-b)
B=(p-4)*F*h+2*(3*F-1)*b/(p+1)-d*(F*(1-F-P)-K)
qdot=q.diff(b)*((p+1)*(h-b)-H*b)+q.diff(x)*xdot
zero(B-(p+2*H)*q-qdot-base-d*K-L*H-T*P)
zero(s.diff(h.subs(x,delta/F),F)+d.subs(x,delta/F))
A=s.cancel((x*base).subs(F,delta/x))
M=s.cancel((4*d*L-T**2).subs(F,delta/x))
T=T.subs(F,delta/x)

def bern(v):
    pol=s.Poly(s.cancel(v),x,b)
    D,E=pol.degree_list()
    assert pol.domain==s.QQ
    terms=[(i,j,R(c)) for (i,j),c in pol.terms()]
    return [[sum((c*R(comb(r,i)*comb(u,j),comb(D,i)*comb(E,j))
                  for i,j,c in terms if i<=r and j<=u),R(0))
             for u in range(E+1)] for r in range(D+1)]

def split(row,cut):
    left,right=[],[]
    while row:
        left.append(row[0])
        right.append(row[-1])
        row=[u+(v-u)*cut for u,v in zip(row,row[1:])]
    return left,right[::-1]

def subdivide(a,axis,cut=R(1,2)):
    rows=a if axis else list(zip(*a))
    pairs=[split(r,cut) for r in rows]
    return [side if axis else list(zip(*side)) for side in zip(*pairs)]

def test(*polys):
    # Restrict the first coordinate to [delta,1], then certify both halves
    # at every unresolved node. Any one strictly positive polynomial suffices.
    matrices=[subdivide(bern(u),0,R(delta))[1] for u in polys]
    def rec(mats,dep):
        if any(min(map(min,mat))>0 for mat in mats):
            return (1,dep)
        if dep>=22:
            raise ValueError("inconclusive")
        pairs=[subdivide(mat,dep%2) for mat in mats]
        left,right=[rec(ms,dep+1) for ms in zip(*pairs)]
        return left[0]+right[0],max(left[1],right[1])
    return rec(matrices,0)

print("8/9 certificate: derivative checked with the five-term polynomial.")
for label,polys in (("q reduced",[q/(x**2*b**7)]),
                    ("H coefficient reduced",[L/(x**2*b**7)]),
                    ("x B0",[A]),("T or discriminant",[T/x**3,M/x**6])):
    count,depth=test(*polys)
    print(label,"positive across the rectangle. Leaves",count,"max depth",depth)
print("8/9 certified for the algebraic sign test, including equality.")

# A rejected grid fit at 9/10. At x=1, b=3/5 the coefficient of H
# divided by x^2 b^6 is negative. Rows b^(6+i), columns x^(2+j).
coeff=[[-1826317,111835695,-107558931,872652],
       [-26426768,-200000000,80483542,132463541],
       [152316006,-108997325,168154946,-200000000],
       [-200000000,200000000,129213822,-122185222],
       [102458102,-71178767,-200000000,163681885]]
failure=sum(Q(t,10**8)*(2+i-j)*Q(3,5)**i for i,row in enumerate(coeff) for j,t in enumerate(row))
assert failure<0
print("Rejected 9/10 fit at x=1,b=3/5: reduced H coefficient",failure)

# A stationary obstruction for the full algebraic relaxation, not the PDE.
p,h=s.symbols("p h",positive=True)
H=(1-F)/(2*F)
P=(1-F)/2
K=F**2*H
b=(p+1)*h/(p+1+H)
zero(H*K-P**2)
zero(1-F-P-F*H)
zero((p+1)*(h-b)-H*b)
zero(F*(1-F-P)-K)
expr=((p-4)*F*h+2*(3*F-1)*b/(p+1))*(p+1+H)/h
zero(expr-F*(p**2-Q(7,2)*p+4)-(p-8)/2)
zero(expr.subs(p,Q(11,2))-15*F+Q(5,4))
assert s.solve((1-F)/(2*F)-1,F)==[Q(1,3)]
print("Stationary algebraic obstruction verified, with endpoint zero at F=1/12.")

# Slab calculation in duration.md, now using polar variables.
D,P,X=s.symbols("D P X",real=True)
source=D-P-D*(X+P)/F+P*(D-X)/F
zero(source.subs(X,(1-F)/2)+(1-3*F)*(D+P)/(2*F)+2*P)
assert Q(11,12)-Q(5,8)==Q(7,24) and Q(7,24)*6==Q(7,4)
assert sum(Q(7,4)**i/s.factorial(i) for i in range(5))>5
assert Q(3,8)*4-Q(5,24)==Q(31,24)
assert 96**2<31**2*12
print("Slab momentum cancellation and proper-time coefficient verified.")
