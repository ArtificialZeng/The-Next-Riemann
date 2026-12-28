from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm, prod, comb
checks=0
def ck(b):
    global checks
    assert b
    checks+=1

def weights(h):
    den=[prod(x-y for y in h if y!=x) for x in h]
    D=lcm(*map(abs,den))
    return D,[D//a for a in den]
for r in range(1,8):
    for h in combinations(range(-4,6),r+1):
        D,w=weights(h)
        for s in range(r):
            ck(sum(a*x**s for a,x in zip(w,h))==0)
        ck(sum(a*x**r for a,x in zip(w,h))==D)
        ck(all(a for a in w))
        count=0
        for signs in product((-1,1),repeat=r+1):
            a=[s*abs(v) for s,v in zip(signs,w)]
            moments=[sum(v*x**j for x,v in zip(h,a)) for j in range(r)]
            if not any(moments):
                ck(a==w or a==[-v for v in w])
                count+=1
        ck(count==2)
        for b in range(1,5):
            ck(Q(count,2**(r+1))==Q(1,2**r))
for r in range(1,31):
    D,w=weights(tuple(range(r+1)))
    g=gcd(*w)
    ck([v//g for v in w]==[(-1)**(r-j)*comb(r,j) for j in range(r+1)])
print(f"Trace Chebyshev locking: {checks} exact supporting checks")
