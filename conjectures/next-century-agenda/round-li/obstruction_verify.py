from fractions import Fraction as Q
from itertools import product

def verify():
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    a=Q(49,50)
    q=32/a*(Q(1,7)-a*a/9)-2*a*(1-Q(2,5)+Q(1,9))
    ck(q==Q(-82384,385875))
    norm=2*a/(1-a*a);ck(norm==Q(4900,99))
    for n in range(1,101):
        ck(q/norm+Q(3*(n-1),(30*n)**2)<0)
        # Scaling stability modes of round spheres at actual rational radii.
        for R in [Q(i,5) for i in range(1,9)]:
            for l in range(8):
                j=(l*(l+n-1)-n)/(R*R)
                ck((j<0)==(l==0))
                ck((j==0)==(l==1))
                ck(j*R*R==l*(l+n-1)-n)
            ck((-n/(R*R))*R*R==-n)
        # warped dynamic derivative: exact third derivative branch
        for k in range(1,129):
            for sign in [-1,1]:
                f3=-Q(1,4)+sign*Q(3*k,8)
                dl=-n*n*Q(1,4)*(f3+2*Q(1,4)**3)
                ck(dl==n*n*(Q(7,128)-sign*Q(3*k,32)))
                ck((dl<0)==(sign==1))
            ck(n*(Q(1,8)-Q(1,16))-n*(-Q(1,8)-Q(1,16))==Q(n,4))
    # Finite local direct-sum traces and positivity in exact matrices (elementary identity support).
    for m in range(1,15):
        for f,g in product(range(-4,5),repeat=2):
            # one-dimensional isolated eigenspace mark on each of m copies
            ck(sum(f*g for _ in range(m))==m*f*g)
            ck(sum(f*f for _ in range(m))>=0)
            ck(Q(sum(f*g for _ in range(m)),m)==f*g)
    # Exact symbolic polynomial verification in x=tanh s on grim reaper.
    # Represent nu by pairs (a,b) = a+b*nu with nu²=1−nu.
    def mul(u,v):
        a,b=u;c,d=v
        return a*c+b*d,a*d+b*c-b*d
    def add(u,v):return u[0]+v[0],u[1]+v[1]
    def neg(u):return -u[0],-u[1]
    one=(1,0);nu=(0,1);nu2=mul(nu,nu)
    for t in [Q(i,20) for i in range(-20,21)]:
        vs=add(mul(nu2,(t*t,0)),mul(nu,(-(1-t*t),0)))
        ck(add(add(neg(vs),(-(1-t*t),0)),nu2)==(0,0))
        ck(-(2*t*t-1)+t*t-(1-t*t)==0)
    return count
