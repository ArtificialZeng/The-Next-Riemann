"""Exhaustive exact checks of the adjacent-root proof, and interval constants."""
import math
import itertools
from fractions import Fraction as F
from flint import arb,ctx
from math import comb as C
def L(n,j,x):
    # Krawtchouk polynomial coefficient of (1-u)(1+u)^(n-x)(1-u)^x
    if x==-1:return C(n+1,j)
    return sum((-1)**i*C(x+1,i)*C(n-x,j-i) for i in range(j+1))
def value(n,roots):
    return F(sum(C(n,x)*math.prod((a-x) for a in roots) for x in range(n+1)),
             (1<<n)*math.prod(roots))
def check():
    count=pairs=triangles=0
    for n in range(2,21):
        for i in range(n//2+1):
            for j in range(i+1):
                z=sum(C(n,x)*(L(n,i,x)*L(n,j,x-1)+L(n,j,x)*L(n,i,x-1))
                      for x in range(n+1))
                assert z==(2**(n+1))*(L(n,i,0) if i==j else 0)
                triangles+=1
        for m in range(1,n//2+1):
            c=C(n,m)
            D=[L(n,i,0) for i in range(m+1)]
            R=sum(F(L(n,i,-1)**2,D[i]) for i in range(m+1))
            assert sum(D)==c and R>0
            B=sum(C(n,i) for i in range(m+1))
            cross=sum(C(n+1,i) for i in range(m+1))
            minim=None
            for heads in itertools.combinations(range(1,n-m+1),m):
                roots=[a+j+k for j,a in enumerate(heads) for k in (0,1)]
                t=value(n,roots)
                # t>=2/(cross+sqrt(c*R)), avoiding irrational arithmetic.
                assert t>0 and (2/t<=cross or (2/t-cross)**2<=c*R)
                assert t>=F(n+1-2*m,(n+1)*c)
                if minim is None or t<minim: minim=t
                count+=1
            assert minim<=F(1,B)
            pairs+=1
        if n in [8,12,16,20]:
            m=n//4
            v=min(value(n,[a+j+k for j,a in enumerate(T) for k in (0,1)])
                  for T in itertools.combinations(range(1,n-m+1),m))
            print("n,k",n,2*m,"max atom",v,"square upper",F(1,sum(C(n,i) for i in range(m+1))))
    print("n,m pairs",pairs,"root sets",count,"shift identities",triangles)
def constants():
    ctx.prec=170
    def H(x):return -(x*x.log()+(1-x)*(1-x).log())/arb(2).log()
    d=arb(1)/2-1/arb.pi()
    p=arb(1)/1000
    r=arb(157)/100000
    kl=(p*(p/r).log()+(1-p)*((1-p)/(1-r)).log())/arb(2).log()
    u=arb(1)/2+2*d*(1-2*r).log()/arb(2).log()+2*kl
    assert u<arb(49870)/100000
    print("binary delta",d)
    print("order zero exponent",H(d/2))
    print("lower gap",arb(1)/2-H(d/2))
    print("predicted gap",H(d)-H(d/2))
    print("old bound p=0",H(arb(1)/2-(d*(1-d)).sqrt()))
    print("old bound p=.001",H(arb(1)/2-(d*(1-d)).sqrt())-H(p))
    print("new bound p=.001",u)
    assert arb(1)/2-H(d/2)>arb(607)/10000
if __name__=="__main__":
    if not __debug__:raise RuntimeError("enable assertions")
    check()
    constants()
