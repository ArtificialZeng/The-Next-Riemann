"""Rational enclosures for the two-shell diagnostic. Python 3.10+, no dependencies.
For an isolated junction model only. No Einstein-Vlasov evolution is solved.
"""
from fractions import Fraction as Q
from math import isqrt

def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")

def sqrt_bounds(x):
    require(x >= 0)
    d = 10**14
    k = isqrt((x.numerator*d*d)//x.denominator)
    return Q(k,d), Q(k+1,d)

def enclose(x):
    d=10**7
    return Q((x*d).__floor__(),d), Q((x*d).__ceil__(),d)

a=Q(3,10)
z=Q(63,200)
x=(1-z)/2
m=x-a*a/2
M=(1-z*z)/2
b=(M-m)/a
k=m/a

# Local orthonormal frame of the central Minkowski region at crossing.
# Gradients (time, radial) on the four sides. Subtract a*n per crossing.
gamma=x/a
s2=gamma*gamma-1
require(s2>0 and 0<z<Q(1,3))
require(1-2*m==(1-x)**2-a*a*s2)
require(1-2*M==z*z)
require(m-(M-m)==a*a*(2*gamma**2-1))
# Areal speeds: sqrt(s2) for the inner and z*sqrt(s2) for the outer.
require((k-a/2)**2-(1-2*m)==s2)
require((b+a/2)**2-(1-2*m)==z*z*s2)
require(0<2*m<2*M<1 and 2*M>Q(8,9))

# Independent transparent collision test via Eq. 29 of arXiv:1807.05190.
f1,f2,f3=Q(1),1-2*m,1-2*M
d12=(a*a-f1-f2)**2-4*f1*f2
d23=(a*a-f2-f3)**2-4*f2*f3
target=2*f2*(a*a+(f1+f3-f2)/2-f2)+(a*a-f1)*(a*a-f3)
require(d12>0 and d23>0 and target>0 and d12*d23==target**2)

# Inner shell after crossing: sqrt(1+rdot^2)=k*r+a/(2*r^2).
def cubic(r):
    return k*r**3-r*r+a/2
lo,hi=Q(69,100),Q(7,10)
require(cubic(lo)<0<cubic(hi) and 3*k*lo>2)
for _ in range(50):
    mid=(lo+hi)/2
    if cubic(mid)<0: lo=mid
    else: hi=mid
require(2*m<lo and k*lo**3>a and k*lo-a/(2*lo**2)>0)
# The outer shell must pass the barrier. With y=1/r, P=y^2 rdot^2
# = b^2-y^2+(m+M)y^3+a^2 y^6/4, and U=y sqrt(rdot^2+h).
# Its Schwarzschild-time excess integrand above a null ray is
# 1 / [sqrt(P)*(U+sqrt(P))]. Bound this over every cell of [0,1].
require(b>a/2)
def excess(j,N):
    y=Q(j,N)
    Y=Q(j+1,N)
    p=b*b-Y*Y+(m+M)*y**3+a*a*y**6/4
    require(p>0)
    u=b+a*y**3/2
    v=sqrt_bounds(p)[0]
    return enclose(1/(v*(u+v)))[1]

# Inner round trip. Put r=r_b+(1-r_b)*t^2, F_i=(r-r_b)*D*(k*r^3+r^2+a/2)/r^4.
# D=k*(r^2+r*r_b+r_b^2)-(r+r_b) increases in both arguments.
require(3*k*lo>2)
def round_trip(j,N):
    t=Q(j,N)
    T=Q(j+1,N)
    l=lo+(1-lo)*t*t
    u=hi+(1-hi)*T*T
    D=k*(u*u+u*hi+hi*hi)-u-hi
    B=k*u**3+u*u+a/2
    h=1-2*m/u
    num=4*sqrt_bounds(1-hi)[0]*(k*l**3-a/2)
    den=h*sqrt_bounds(D*B)[1]
    require(num>0 and den>0)
    return enclose(num/den)[0]

def report(N):
    out=sum(excess(j,N) for j in range(N))/N
    back=sum(round_trip(j,N) for j in range(N))/N
    print("cells",N,"outer excess <=",out,"inner round trip >=",back)
    return back-out

def ceiling():
    # Analytic monotonicity and endpoint reductions are in 03-shells.md.
    p=Q(7,20)
    d0=Q(21,500)
    r=Q(6,5)
    mu=p-(p-d0)**2/2
    require(Q(27,8)*mu**2>p-d0 and Q(27,4)*mu*(Q(1,2)+d0)>1)
    c=(r-1/r**2)/2
    for d in (0,d0):
        slope=r*p/(p-d)-c/2
        require(slope>0 and slope**2>1/r)
        for zz in (0,Q(3,10)):
            upper=slope*zz+c*(Q(1,2)-d)
            require(0<upper and upper**2<1-(1-zz**2)/r)
    print("ceiling endpoint checks passed, 2M < 91/100 in the specified single-crossing class")

if __name__=="__main__":
    print("M",M,"m",m,"2M",2*M,"excess over 8/9",2*M-Q(8,9))
    print("inner turning radius enclosed by",enclose(lo)[0],enclose(hi)[1])
    print("inner compactness below",enclose(2*m/lo)[1])
    sep=report(4096)
    require(sep>0)
    print("after the inner bounce, outward time separation >=",sep)
    ceiling()
    print("PASS for the ideal shell model only")
