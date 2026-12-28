from fractions import Fraction as F
from itertools import product

def run():
    n=0
    def ck(x):
        nonlocal n
        assert x
        n+=1
    # Rational rapidities for axial momentum.
    for a,b in product(range(1,35),repeat=2):
        if a<=b:continue
        t=F(a,b);r=(t-1/t)/2;q=(t+1/t)/2
        ck(q*q-r*r==1)
        for g in (-3,-2,-1,0):
            p=r**(g+2)
            trans=2*p*(1+1/q);drift=-4*p/q
            W=trans+drift
            ck(W==2*p*(1-1/q) and W>0)
            Z=2*r
            ck(4*Z**(g+2)/q-4*Z**(g+2)/q==0)
            for mass in (F(1,10),F(1,4),F(2,5)):
                coeff=2*mass*(1-2*mass)*W
                ck(coeff>0)
                ck(coeff==F(1,2)*4*mass*(1-2*mass)*W)
    r=F(4,3);q=F(5,3)
    ck(2/r*(1-1/q)==F(3,5))
    return n
if __name__=='__main__':print(run())
