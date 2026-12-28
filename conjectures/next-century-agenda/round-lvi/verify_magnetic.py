from itertools import product
from collections import Counter
from math import prod
def c(mask,j):
    s=(-1)**((mask&((1<<j)-1)).bit_count()+((mask>>j)&1))
    return mask^(1<<j),s
def star(mask,n):
    inds=[i for i in range(n) if mask>>i&1]
    # sign e_I wedge e_Ic = orientation
    p=len(inds)
    return mask^((1<<n)-1),(-1)**(sum(inds)-p*(p-1)//2)
def run():
    count=0
    def ck(b):
        nonlocal count
        assert b;count+=1
    for n in (4,8,12):
        for m in range(1<<n):
            for j in range(n):
                a,s=c(m,j);b,t=c(a,j);ck(b==m and s*t==-1)
                for h in range(j):
                    a,s=c(m,j);b,t=c(a,h)
                    aa,ss=c(m,h);bb,tt=c(aa,j);ck(b==bb and s*t==-ss*tt)
            a=m;s=1
            for j in reversed(range(n)):
                a,t=c(a,j);s*=t
            b,t=star(m,n);p=m.bit_count()
            ck(a==b and (-1)**(n//4)*s==(-1)**(p*(p-1)//2+n//4)*t)
        # joint pair involution trace multiplicities from explicit pair modules
        l=n//2
        ck(sum(2**l for _ in product((-1,1),repeat=l))==2**n)
        ck(sum(prod(s)*2**l for s in product((-1,1),repeat=l))==0)
    # units: scalar |b| oscillator degeneracy; all-form pair Clifford eigenspace dim2.
    def one(b,maxe):
        a=Counter();z=Counter()
        for q in range(maxe+1):
            for s in (-1,1):
                e=(2*q+1)*abs(b)-b*s
                if e<=maxe:
                    a[e]+=2*abs(b);z[e]+=s*2*abs(b)
        return a,z
    for b in range(1,9):
        for e in range(65):
            a,z=one(b,e);c_,w=one(-b,e)
            ck(a==c_ and all(w[j]==-z[j] for j in set(w)|set(z)))
            ck(z[0]==2*b and all(v==0 for j,v in z.items() if j))
    def conv(a,b,cut):
        z=Counter()
        for i,x in a.items():
            for j,y in b.items():
                if i+j<=cut:z[i+j]+=x*y
        return z
    for l in (2,4):
        for bs in product((-3,-2,-1,1,2,3),repeat=l):
            a=Counter({0:1});z=Counter({0:1});a0=Counter({0:1})
            for b in bs:
                u,v=one(b,12);p,_=one(abs(b),12)
                a=conv(a,u,12);z=conv(z,v,12);a0=conv(a0,p,12)
            ck(a==a0)
            ck(z[0]==2**l*prod(bs) and all(v==0 for j,v in z.items() if j))
            ck(a[0]==2**l*prod(map(abs,bs)))
    return count
if __name__=='__main__':print(run())
