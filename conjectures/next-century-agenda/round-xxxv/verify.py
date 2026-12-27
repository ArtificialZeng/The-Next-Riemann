"""Exact supporting identities and finite stress tests; not a proof of ACR."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import prod
checks=Counter()
def check(name,condition):
    assert condition,name
    checks[name]+=1
def det(A):
    A=[list(map(F,row)) for row in A]; n=len(A); ans=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return F(0)
        if j!=i:A[i],A[j]=A[j],A[i];ans=-ans
        p=A[i][i];ans*=p
        for j in range(i+1,n):
            q=A[j][i]/p
            for k in range(i+1,n):A[j][k]-=q*A[i][k]
            A[j][i]=0
    return ans
for n in range(2,13):
    # Atomic isotropic frame exactly realizes identity and Hadamard budget.
    for i,j in product(range(n),repeat=2):
        check('atomic isotropic measure',sum(F(int(a==i)*int(a==j),n) for a in range(n))==F(int(i==j),n))
    for k in range(1,21):
        t=F(k,40)
        # spherical fourth-moment expression for linear angular residual.
        ell=[-F(2*(n-1),n*(n+2))]+[F(2,n*(n+2))]*(n-1)
        check('residual traceless',sum(ell)==0)
        D=prod(1-n*t*v for v in ell)
        check('residual inverse expands',0<D<1)
    for d in (1,2,4,8):
        if n%d:continue
        h=n+d-2
        check('symmetric derivative equality',F(h+2,n)/ (1+F(d,n))==1)
        check('isotropic determinant equality',(F(n+d,n)**n)/(1+F(d,n))**n==1)
# Pair smoothing for the full valid interval c <= 2+2sqrt(2).
for ci in range(0,49):
    c=F(ci,10)
    for ti in range(1,21):
        t=F(ti,20)
        for ki in range(1,11):
            x=t*F(ki,20);y=t-x;p=x*y; pmax=t*t/4
            check('pair derivative nonnegative',1+c*t-c*c*p>=0)
            check('pair smoothing squared',p/(1+c*t+c*c*p)**2<=pmax/(1+c*t+c*c*pmax)**2)
# CH2 a=12, paired covariance. Exact determinant is positive rational.
H=[F(1,3)]*2+[F(1,6)]*2
a=12;n=4
D2=F((n+a)**(2*n),n**n)*prod(H)/prod((1+a*v)**2 for v in H)
check('CH2 anisotropic exact overbudget',D2==F(2048,2025)**2)
for ai in range(1,25):
    a=F(ai)
    for xi in range(0,20):
        x=F(xi,20);lam=[(1+x)/4]*2+[(1-x)/4]*2
        jac2=F((4+a)**8,4**4)*prod(lam)/prod((1+a*v)**2 for v in lam)
        j=(1-x*x)/(1-(a/(a+4))**2*x*x)**2
        check('CH2 paired formula',jac2==j*j)
# Correct entropy barycenter CH2: squared bound for all pair masses/differences.
for i in range(1,40):
    t=F(i,40)
    for j,k in product(range(20),repeat=2):
        s=t*F(j,20);r=(1-t)*F(k,20)
        check('CH2 entropy bound',16*(t*t-s*s)*((1-t)**2-r*r)<=(1-s*s)**2*(1-r*r)**2)
# Exact spherical candidate quantities via rational half-angle parametrization.
def trig(u):return 2*u/(1+u*u),(1-u*u)/(1+u*u)
for i in range(1,20):
    sr,cr=trig(F(i,40))
    assert 0<sr<1 and cr>0
    for j in range(1,i):
        ss,cs=trig(F(j,40))
        check('cap antipodal gradient sum nonzero',4*cr*cr*ss*ss/(1-(cr*cs)**2)>0)
    for j in range(i+1,40):
        sc,cc=trig(F(j,40))
        check('cap cosine projection expands',sc*cr>sr*cc)
    for n in range(2,11):
        # Squared singular values in each radial parametrization.
        check('orthographic inverse volume',1/cr**2>=1)
        check('chord inverse volume',((1+cr)/2)**(n-2)<=1)
        check('chord global budget',F(2,1+cr)**n>=1)
# Constant conformal perturbation Riccati coefficients.
for i in range(-20,21):
    f=F(i,7);k1=2*f;k2=-4*f*f;q1=-f;q2=f*f
    check('constant Riccati first variation',2*q1+k1==0)
    check('constant Riccati second variation',2*q2+2*q1*q1+k2==0)
# Hyperbolic near-equality distance identity and marked-volume sandwich arithmetic.
for x,y in product(range(-10,11),range(1,21)):
    x=F(x,3);y=F(y,5)
    check('upper half plane cosh identity',(x*x+y*y+1)/(2*y*y)==(1+(x/y)**2+1/y**2)/2)
for n in range(2,10):
    for i in range(1,20):
        eps=F(i,20)
        check('volume scale sandwich',(1-eps)**n<=1<=(1+eps)**n)
for key in sorted(checks):print(f'{key}: {checks[key]:,}')
print(f'TOTAL: {sum(checks.values()):,} exact supporting checks passed; no conjecture certified.')
