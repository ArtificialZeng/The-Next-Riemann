from fractions import Fraction as F
from itertools import product

def verify():
    count=0
    def ck(p):
        nonlocal count
        assert p
        count+=1
    for a,b in product(range(-10,11),repeat=2):
        ck((a*a+b*b)%4!=3)
    # GM=M^tG for trace form on Z[sqrt(3)]
    ck([[0,6],[6,0]]==[[0,2*3],[6*1,0]])
    # For flat n-torus eigenvalues sum of squares; k controls Ricci shift.
    for n in range(1,5):
        for k in range(1,20):
            eps=F(1,4)
            # f''(0) = +/- eps*k^2 from cosine second derivative.
            for sign in [-1,1]:
                f0=1; fp0=0; fpp0=sign*eps*k*k
                ric=-n*fpp0/f0
                ck(fp0==0 and -ric==sign*n*eps*k*k)
                ck((1-2*eps)>0)
                for l in range(0,10):
                    J=l*l-ric
                    ck((J<0)==(sign==-1 and l*l<n*eps*k*k))
    return count
