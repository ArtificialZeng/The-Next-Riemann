"""Exact action/degree calculations for the actual small-Hamiltonian model."""
from fractions import Fraction as F
from itertools import product
from math import comb

def run():
    count=0
    def check(ok):
        nonlocal count
        assert ok
        count+=1
    for n in range(2,7):
        m=2*n
        for k in range(1,13):
            eps=F(1,1000*k)
            weights=[eps/F(2)**j for j in range(1,m+1)]
            base=[(sum((v*w for v,w in zip(sign,weights)),F(0))*k,
                   sign.count(1)) for sign in product((-1,1),repeat=m)]
            check(len({a for a,_ in base})==2**m)
            for j in range(m+1):
                check(sum(b==j for _,b in base)==comb(m,j))
            hi=k*sum(weights)
            check(max(a for a,_ in base)==hi)
            check(min(a for a,_ in base)==-hi)
            for s in (F(0),F(1,100000),F(1,50000)):
                for mean in (F(1,31),F(2,15),F(1,2)):
                    a=[(v-k*s*mean+(k*s if j==m else 0),j) for v,j in base]
                    b=[(v-k*s*mean,j) for v,j in base]
                    check(max(v for v,_ in a)-min(v for v,_ in a)==2*hi+k*s)
                    check(max(v for v,_ in b)-min(v for v,_ in b)==2*hi)
                    check(sum(j==m for _,j in a)==1)
                    check(sum(j==0 for _,j in a)==1)
                    for (v,j),(x,l),(y,h) in zip(base,a,b):
                        check(j==l==h and y==v-k*s*mean and x-y==(k*s if j==m else 0))
    # Exact occupation response for a finite list of samples of a bounded bump.
    for k in range(1,7):
        for z in product((F(0),F(1,4),F(1)),repeat=k):
            slope=sum(z,F(0))
            check(0<=slope<=sum(v>0 for v in z)<=k)
            check(slope-F(k,5)==sum((v-F(1,5) for v in z),F(0)))
    return count

if __name__=='__main__':
    print(run())
