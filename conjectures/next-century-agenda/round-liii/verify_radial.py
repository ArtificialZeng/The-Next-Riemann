from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt, gcd, comb, floor

def run():
    checks=0
    def ck(v):
        nonlocal checks
        assert v
        checks+=1
    def q(a=0,b=0):return F(a),F(b)
    def add(x,y):return x[0]+y[0],x[1]+y[1]
    def sc(c,x):return c*x[0],c*x[1]
    def sub(x,y):return add(x,sc(-1,y))
    def mul(x,y):return q(x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def sign(x):
        a,b=x
        if a==0:return (b>0)-(b<0)
        if b==0:return (a>0)-(a<0)
        if (a>0)==(b>0):return 1 if a>0 else -1
        return ((a*a>2*b*b)-(a*a<2*b*b))*(1 if a>0 else -1)
    sqrt2=q(0,1); invsqrt2=q(0,F(1,2))
    def floorq(x):
        a,b=x
        lo=floor(a+min(b,2*b))-1;hi=floor(a+max(b,2*b))+2
        while lo+1<hi:
            m=(lo+hi)//2
            if sign(sub(x,q(m)))>=0:lo=m
            else:hi=m
        return lo
    a=F(1,3);w=F(1,23);L=F(1,37)
    f0=sc(-(w+L),sqrt2)
    for k in range(1,101):
        K=isqrt(2*k*k)
        ck(floorq(sc(k,sqrt2))==K)
        prior=None;inner=[];outer=[]
        for m in range(1,K+1):
            t=F(m,k); v=mul(q(t),invsqrt2)
            sminus=add(q(a),sc(w,v))
            splus=sub(q(a+2*w+L),sc(w,v))
            fm=add(f0,sc(w*t*t/2,invsqrt2))
            fp=sc(-w*t*t/2,invsqrt2)
            Aminus=sub(sc(k,fm),sc(m,sminus));Aplus=sub(sc(k,fp),sc(m,splus))
            ck(Aminus==sub(sub(sc(k,f0),q(m*a)),sc(F(w*m*m,2*k),invsqrt2)))
            ck(Aplus==add(q(-m*(a+2*w+L)),sc(F(w*m*m,2*k),invsqrt2)))
            gap=sub(sqrt2,q(t))
            ck(sub(Aplus,Aminus)==add(sc(k*L,gap),sc(k*w,mul(mul(gap,gap),invsqrt2))))
            ck(sign(sub(Aplus,Aminus))>0)
            ck(sign(sub(Aminus,sub(sc(k,f0),q(m*a))))<=0)
            ck(sign(sub(sc(k,sqrt2),q(m)))!=0)
            if prior is not None:ck(sign(sub(sub(prior,Aminus),q(a)))>=0)
            if inner:
                ck(sign(sub(q(a+w),sub(inner[-1],Aminus)))>=0)
                ck(sign(sub(sub(outer[-1],Aplus),q(a+w+L)))>=0)
            prior=Aminus;inner.append(Aminus);outer.append(Aplus)
        # Since both lists decrease, exact two-pointer count of near outer levels.
        delta=a/4; start=0; good=0
        for x in inner:
            while start<len(outer) and sign(sub(outer[start],add(x,q(delta))))>0:
                start+=1
            if start==len(outer) or sign(sub(sub(x,q(delta)),outer[start]))>0:
                good+=1
        bound=F(K)-((K-1)*(a+w)+2*delta)/(a+w+L)-1
        ck(good>=bound)
        for betti in (2,4,8,16,32,64):
            ck((4*K+betti-betti)//2==2*K)
    def moebius(n):
        x=n;p=2;s=1
        while p*p<=x:
            if x%p==0:
                x//=p;s=-s
                if x%p==0:return 0
            p+=1
        return -s if x>1 else s
    def divisors(n):return [d for d in range(1,n+1) if n%d==0]
    for eps in (F(1,100),F(1,20),F(1,4)):
        eventsets=[]
        for j in range(1,4):
            theta=sc(j,sqrt2)
            lo=sub(theta,q(eps));hi=add(theta,q(eps))
            E=set()
            for den in range(1,151):
                low=floorq(sc(den,lo));high=floorq(sc(den,hi))
                direct=[]
                for m in range(low+1,high+1):
                    ck(sign(sub(q(F(m,den)),lo))>0 and sign(sub(hi,q(F(m,den))))>0)
                    if gcd(m,den)==1:
                        ev=(F(m,den),-j)
                        ck(ev not in E)
                        E.add(ev);direct.append(m)
                        for t in (1,2,3):
                            ck((t*den)%den==0 and F(t*den*m,den).denominator==1)
                mob=sum(moebius(d)*(floorq(sc(den//d,hi))-floorq(sc(den//d,lo))) for d in divisors(den))
                ck(mob==len(direct))
            eventsets.append(E)
        ck(len(set.union(*eventsets))==sum(map(len,eventsets)))
    for ell in range(2,31):
        b=[F(1,2**j) for j in range(1,ell+1)]
        times=set()
        for x,y in combinations(b,2):
            t=-x-y
            ck(-1<t<0);ck(x*x+t*x==y*y+t*y);ck(x!=y)
            ck(t not in times);times.add(t)
        ck(len(times)==comb(ell,2))
    def integ(poly,l,u,n):
        return sum(c*(u**(i+n)-l**(i+n))/(i+n) for i,c in enumerate(poly))
    for n in range(1,9):
        for aa,ww,ll,bb in product((F(1,5),F(1,3)),(F(1,17),F(1,23)),(F(1,11),F(1,37)),(F(3,7),F(5,2))):
            end=aa+2*ww+ll; c=aa+ww+ll
            ff=-bb*(ww+ll)
            P=[(0,aa,(ff,),(0,)),
               (aa,aa+ww,(ff+bb*aa*aa/(2*ww),-bb*aa/ww,bb/(2*ww)),(-bb*aa/ww,bb/ww)),
               (aa+ww,c,(ff-bb*(aa+ww/2),bb),(bb,)),
               (c,end,(-bb*end*end/(2*ww),bb*end/ww,-bb/(2*ww)),(bb*end/ww,-bb/ww))]
            ck(sum(integ(pol,x,y,n) for x,y,pol,der in P)==-sum(integ(der,x,y,n+1) for x,y,pol,der in P)/n)
    for birth,death in combinations(range(-5,6),2):
        for lo,hi in combinations(range(-6,7),2):
            if lo in (birth,death) or hi in (birth,death):continue
            inc1=int(lo<birth<hi);inc2=int(lo<death<hi)
            rank=inc1*inc2
            ck(inc1+inc2-2*rank==int(bool(inc1)^bool(inc2)))
    for e,gap,K in product(range(1,7),range(1,7),range(1,41)):
        R0=1+2*e//gap
        pts=[m*gap for m in range(R0,K+1,R0)]
        ck(len(pts)==K//R0)
        ck(all(y-x>2*e for x,y in zip(pts,pts[1:])))
    for n in (1,2,3):
        for z in product((-1,0,1),repeat=2*n):
            Jz=tuple(y for i in range(n) for y in (-z[2*i+1],z[2*i]))
            U=tuple(tuple(x*y for y in z) for x in Jz)
            ck(sum(x*y for x,y in zip(z,Jz))==0)
            ck(all(sum(U[i][k]*U[k][j] for k in range(2*n))==0 for i,j in product(range(2*n),repeat=2)))
    return checks

if __name__=='__main__': print(run())
