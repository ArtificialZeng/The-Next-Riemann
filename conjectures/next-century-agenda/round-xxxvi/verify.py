"""Reproducible exact supporting identities + explicitly numerical cap optimization.
The analytic proofs, not finite tests, establish the stated theorems.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb, sin, cos, sqrt, pi, isfinite
import random

checks=Counter()
def check(name,condition):
    assert condition,name
    checks[name]+=1
def S(sheet,u):
    offsets=[max(a-b for a,b in zip(row,u)) for row in sheet]
    return tuple(max(row[i]-c for row,c in zip(sheet,offsets)) for i in range(len(u)))
def norm(a,b):return max(abs(x-y) for x,y in zip(a,b))
rng=random.Random(360027)
for m in range(2,12):
    for k in range(120):
        sheet=[tuple(F(rng.randint(-30,30),7) for _ in range(m)) for _ in range(2+k%11)]
        u=tuple(F(rng.randint(-20,20),5) for _ in range(m))
        v=tuple(F(rng.randint(-20,20),5) for _ in range(m))
        su=S(sheet,u);sv=S(sheet,v)
        check('max-plus dominated by input',all(a<=b for a,b in zip(su,u)))
        check('max-plus nonexpansion',norm(su,sv)<=norm(u,v))
        check('max-plus idempotence',S(sheet,su)==su)
        for row in sheet:check('sheet fixed',S(sheet,row)==row)
        perm=list(range(m));rng.shuffle(perm);c=tuple(F(rng.randint(-12,12),11) for _ in range(m))
        def T(p):return tuple(p[j]+c[i] for i,j in enumerate(perm))
        check('affine covariance',S([T(p) for p in sheet],T(u))==T(su))
        for row in sheet:
            check('offset invariant under projector',max(a-b for a,b in zip(row,u))==max(a-b for a,b in zip(row,su)))
# Exact dyadic visual kernel model on finite prefixes of binary-tree ends:
# x|xi is common-prefix length, Jx=|x|-2(x|xi); weights even give rational exponentials.
def lcp(a,b):
    return next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
def two(k):return F(2)**k
for depth in range(1,7):
    ends=list(product((0,1),repeat=depth))
    words=[w for j in range(depth+1) for w in product((0,1),repeat=j)]
    sheet=[tuple(len(w)-2*lcp(w,z) for z in ends) for w in words]
    for k in range(12):
        u=tuple(2*rng.randint(-4,4) for _ in ends)
        sv=S(sheet,u); upper=two(max(u)//2)
        for i,j in product(range(len(ends)),repeat=2):
            if i==j:continue
            check('visual exponential modulus on tree',abs(two(sv[i]//2)-two(sv[j]//2))<=upper*two(-lcp(ends[i],ends[j])))
# Exact finite/ideal order-morphism noncommutation (squared comparison sqrt(5)<1+sqrt(2)).
check('nested-envelope strict noncommutation',F(9,4)**2>5 and F(7,5)**2<2 and F(9,4)-F(7,5)<1)
# Angular moments and Taylor coefficient computation in all dimensions.
def moment(n,k):
    out=F(1)
    for j in range(k):out*=F(2*j+1,n+2*j)
    return out
def mul(a,b,degree=2):
    return [sum((a[i]*b[j-i] for i in range(len(a)) if 0<=j-i<len(b)),F(0)) for j in range(degree+1)]
for n in range(2,101):
    a=F(1,2*(n+2)); b=F(9,8*(n+2)*(n+4))
    check('angular second moment',n*moment(n,1)==1)
    check('arcsine cubic moment',F(n,6)*moment(n,2)==a)
    check('arcsine quintic moment',F(3*n,40)*moment(n,3)==b)
    z=[F(1),3*a,5*b]
    for _ in range(n-1):z=mul(z,[F(1),a,b])
    z=mul(z,[F(1),-F(1,2),-F(1,8)])
    check('all-dimensional quartic cancellation',z==[F(1),F(0),-F(n*n-1,4*(n+2)**2)])
    for i in range(1,51):
        y=F(i,51)
        check('positive Taylor product lower bound',(1+3*a*y)*(1+a*y)**(n-1)>=1+y/2)
        check('uniform squared cap bound',(1-y)*(1+y/2)**2>=(1-y*y)**2)
    # Chart-only inverse budget expansion and exact coefficient.
    check('chart quadratic coefficient',F(n,6)-F(n*(n-1),6*(n+2))==F(n,2*(n+2)))
# Rational binomial moment calibration for n=2; angular-model first moment, covariance and E.
for j in range(1,50):
    c=F(comb(2*j,j),4**j)
    check('angular moment sequence',moment(2,j)==c)
for i,j in product(range(-19,20),repeat=2):
    delta=F(i,30); alpha=F(j,30)
    e11=delta*alpha*(F(2)*(4*moment(2,2)-3*moment(2,1))-3*(4*moment(2,3)-3*moment(2,2)))
    check('angular harmonic exact diagonal',e11==-3*delta*alpha/8)
    d=1-e11*e11
    check('trace-free angular determinant identity',d==1-9*delta*delta*alpha*alpha/64)
    check('angular model expansion',1/d>=1 and ((1/d>1)==bool(delta*alpha)))
# Riccati integral formula (difference of exponentials).
for i,j in product(range(80,101),range(100,121)):
    a=F(i,100);b=F(j,100)
    check('Riccati integrable growth',b<2*a)
    check('Riccati integral',((1/(2*a-b)-1/(2*a+b))/(2*b))==1/(4*a*a-b*b))
# Exact trace and determinant check for rational unit v and all chosen q,q_theta.
for i in range(-10,11):
    t=F(i,11);v=((1-t*t)/(1+t*t),2*t/(1+t*t));w=(-v[1],v[0])
    check('unit angular vector',sum(x*x for x in v)==1)
    for j,k in product(range(-7,8),repeat=2):
        q=F(j,17);qp=F(k,17)
        E=[[q*(int(a==b)-2*v[a]*v[b])+qp*v[a]*w[b] for b in range(2)] for a in range(2)]
        check('pointwise Liouville trace zero',E[0][0]+E[1][1]==0)
        detE=E[0][0]*E[1][1]-E[1][0]*E[0][1]
        detA=(1+E[0][0])*(1+E[1][1])-E[1][0]*E[0][1]
        check('trace-free determinant exact',detA==1+detE)
        check('quadratic lower determinant',detA>=1-(abs(q)+abs(qp))**2)

# Numerical finite-polygon optimization. Evaluate derivatives of the convex
# two-variable chart; maximize inverse Jacobian over (s,theta) by grid and
# coordinate refinement. These are sample estimates, NOT rigorous maxima.
def deriv(m,s,theta,dirs):
    vx=s*cos(theta);vy=s*sin(theta);xx=xy=yy=0.
    for u,v in dirs:
        w=1/sqrt(1-(u*vx+v*vy)**2)
        xx+=w*u*u;xy+=w*u*v;yy+=w*v*v
    z=2/m
    return (xx*z,xy*z,yy*z)
def continuous(s,theta):
    # Positive series (4); evaluate q/s and q'; recurrence for c_j.
    c=1.;x=s*s;p=1.;q=qp=0.
    for j in range(10000):
        cp=c*(2*j+1)/(2*j+2)
        a=2*c*cp*p
        qp+=a;q+=a/(2*j+1)
        if abs(a)<1e-16 and j>5:break
        c=cp;p*=x
    co=cos(theta);si=sin(theta)
    return (qp*co*co+q*si*si,(qp-q)*co*si,qp*si*si+q*co*co)
def budget(s,D):
    a,b,c=D
    return 1/(sqrt(1-s*s)*(a*c-b*b))
def opnorm_sym(a,b,c):
    return abs(a+c)/2+sqrt(((a-c)/2)**2+b*b)
numchecks=0
print("Numerical polygon optimization (sampled maxima of inverse-chart Jacobian; not certified global maxima)")
for r in (0.10,0.30,0.60,1.00,1.40):
    sr=sin(r)
    for m in (3,4,5,6,7,8,12,24,64):
        dirs=[(cos(2*pi*i/m),sin(2*pi*i/m)) for i in range(m)]
        J=(m-1)//2
        maxval=0.;best=(0.,0.)
        # Continuous derivative eigenvalues cached by radius.
        for i in range(21):
            s=sr*i/20
            A0=continuous(s,0)
            for j in range(25):
                th=2*pi*j/(24*m)
                D=deriv(m,s,th,dirs)
                c=cos(th);v=sin(th);qp,q=A0[0],A0[2]
                D0=(qp*c*c+q*v*v,(qp-q)*c*v,qp*v*v+q*c*c)
                err=opnorm_sym(*(a-b for a,b in zip(D,D0)))
                assert err<=s**(2*J)/(1-s*s)+2e-10
                numchecks+=1
                val=budget(s,D)
                assert isfinite(val) and val>0
                if val>maxval:maxval=val;best=(s,th)
        ds=sr/20;dt=2*pi/(24*m)
        for t in range(24):
            s,th=best
            for i,j in product((-1,0,1),repeat=2):
                ss=max(0.,min(sr,s+i*ds));tt=(th+j*dt)%(2*pi/m)
                val=budget(ss,deriv(m,ss,tt,dirs));numchecks+=1
                if val>maxval:maxval=val;best=(ss,tt)
            ds*=0.5;dt*=0.5
        print(f"r={r:.2f} m={m:2d} sample={maxval:.10f} s={best[0]:.7f} theta={best[1]:.7f}")
for k in sorted(checks):print(f"{k}: {checks[k]:,}")
print(f"TOTAL: {sum(checks.values()):,} exact supporting checks passed; {numchecks:,} floating-point polygon evaluations (not proof certificates).")
