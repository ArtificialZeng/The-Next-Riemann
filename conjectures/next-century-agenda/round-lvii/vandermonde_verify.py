from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
def p(s,h,d):
    return (-1)**s*sum(Q(comb(s+1,2*j+1)*(-d)**j*h**(s-2*j),s+1) for j in range(s//2+1))
def vand(h):
    return prod(b-a for a,b in combinations(h,2))
for m in range(1,7):
    for h in combinations(range(-3,4),m):
        ck(vand(h)!=0)
        for s in range(m+2):
            ck(all(isinstance(p(s,a,7),Q) for a in h))
            for d in (1,2,7):
                for a in h:
                    ck(p(s,a,d)==(-1)**s*sum(Q(comb(s,2*j)*(-d)**j*a**(s-2*j),2*j+1) for j in range(s//2+1)))
        for r in range(1,m):
            H=h[:r+1]; D=vand(H)
            W=[Q(D,prod(a-b for b in H if b!=a)) for a in H]
            ck(all(x.denominator==1 for x in W))
            for s in range(r):
                ck(sum(w*a**s for w,a in zip(W,H))==0)
                ck(sum(w*p(s,a,3) for w,a in zip(W,H))==0)
            ck(sum(w*a**r for w,a in zip(W,H))==D)
            ck(sum(w*p(r,a,3) for w,a in zip(W,H))==(-1)**r*D)
for r,t,q in product(range(8),range(8),range(1,6)):
    ck(factorial(t+q)//factorial(t)==prod(range(t+1,t+q+1)))
for dim,B,den in product((1,2,3),(2,3,4),(7,11)):
    a=[Q(2*j+1,den) for j in range(dim)]; occ={}; pair=None
    for k in range(B**dim+1):
        cell=tuple((k*x-int(k*x))*B//1 for x in a)
        if cell in occ:
            pair=(occ[cell],k); break
        occ[cell]=k
    ck(pair is not None)
    q=pair[1]-pair[0]
    ck(1<=q<=B**dim)
    for x in a:
        v=q*x
        ck(min(v-int(v),int(v)+1-v)<=Q(1,B))
print(f"Vandermonde expansion and sampling: {checks} exact supporting checks")
