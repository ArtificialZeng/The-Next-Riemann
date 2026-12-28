from fractions import Fraction as F
from itertools import product
from math import prod

def verify():
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    def df(n):
        return prod(range(n,0,-2))
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))
    for n in range(1,9):
        for k in range(1,n+1):
            s,q=k+1,n-k
            var=F(2*k,s)
            c=F(4*k*k,s*(s+2))
            def moment(indices):
                ex=[indices.count(i) for i in range(n+1)]
                if any(e%2 for e in ex):return F(0)
                m=sum(ex[:s])//2
                sphere=F((2*k)**m*prod(df(e-1) for e in ex[:s]),
                         prod(s+2*j for j in range(m)))
                gauss=prod(2**(e//2)*df(e-1) for e in ex[s:])
                return sphere*gauss
            basis=[tuple(int(i==j) for i in range(n+1)) for j in range(n+1)]
            vectors=basis+[tuple(a+b for a,b in zip(basis[i],basis[j]))
                           for i in range(n+1) for j in range(i)]
            for i,j,l,h in product(range(n+1),repeat=4):
                d=lambda a,b:int(a==b)
                seq=(i,j,l,h)
                if all(x<s for x in seq):
                    expected=c*(d(i,j)*d(l,h)+d(i,l)*d(j,h)+d(i,h)*d(j,l))
                elif all(x>=s for x in seq):
                    expected=4*(d(i,j)*d(l,h)+d(i,l)*d(j,h)+d(i,h)*d(j,l))
                else:
                    se=[x for x in seq if x<s]
                    ax=[x for x in seq if x>=s]
                    expected=2*var if len(se)==len(ax)==2 and se[0]==se[1] and ax[0]==ax[1] else 0
                ck(moment(list(seq))==expected)
            for a in vectors:
                AE,AF=dot(a[:s],a[:s]),dot(a[s:],a[s:])
                tm, tz, tp, total=F(0),F(0),F(0),F(0)
                for i in range(n+1):
                    v=var if i<s else 2
                    e2=sum(a[j]*moment([i,j]) for j in range(n+1) if a[j])
                    e4=sum(a[j]*a[l]*moment([i,i,j,l]) for j in range(n+1) for l in range(n+1) if a[j] and a[l])
                    m=e2*e2/v
                    p=F(0)
                    if i<s:
                        p=(sum(a[j]*a[l]*moment([i,i,j,l]) for j in range(s) for l in range(s) if a[j] and a[l])-(var*a[i])**2)/v
                        ck(p==c*(AE+F(s-2,s)*a[i]**2)/v)
                    tm+=m;tp+=p;tz+=e4/v-m-p;total+=e4/v
                ck(tm==var*AE+2*AF)
                ck(tp==F(2*k*k,k+1)*AE)
                ck(tz==q*var*AE+2*(n+2)*AF)
                ck(total==var*(n+1)*AE+2*(n+3)*AF)
            ev=lambda l,m:F(l*(l+k-1),2*k)+F(m,2)-1
            ck(ev(0,0)==-1)
            ck(ev(1,0)==F(-1,2))
            ck(ev(2,0)==F(1,k))
            if q:
                ck(ev(0,1)==F(-1,2))
                ck(ev(1,1)==0)
                ck(ev(0,2)==0)
            for l,m in product(range(9),range(9 if q else 1)):
                val=ev(l,m)
                ck((2*k*val).denominator==1)
                for target in [F(-1),F(-1,2),F(0),F(1,k)]:
                    ck(val==target or abs(val-target)>=F(1,2*k))
    return count
if __name__=='__main__':
    print(verify(),'exact cylindrical Jacobi supporting checks passed.')
