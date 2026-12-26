#!/usr/bin/env python3
"""Exact targeted checks. Does not verify arbitrary KKT circuits or prove EHCD."""
from fractions import Fraction as F
from itertools import product
from math import log

def selector():
    for g,t in [(F(3,2),F(-7,5)),(F(3,2),F(1,3)),(F(0),F(0))]:
        for bit in (0,1):
            b=g*bit
            sel=min(b,max(t,0))-min(b,max(-t,0))
            assert sel==bit*t
    # KKT Lemma 3.3 arithmetic calibration: rational inputs, shifted integer grid.
    d,N,Lambda,g=2,4,1,F(1)
    tau=2*(d+1)*Lambda*g
    for u in [(F(0),F(0)),(F(1,6),F(-2,3)),(F(1),F(-1))]:
        scales=[]
        for j in range(d+1):
            row=[(d+1)*Lambda*N*(x+Lambda*g)+2*j*Lambda*g for x in u]
            dist=lambda X,T:min(X%T,T-X%T)
            gj=min(g,2*min(dist(X,tau) for X in row))
            scales.append(gj)
            if gj:
                for X,x in zip(row,u):
                    q=int(X//tau)
                    aj=2*(d+1)*q-(d+1)*N*Lambda-2*j
                    assert 0<=x/g-F(aj,(d+1)*N)<F(2,N)
                    for k in range(5):
                        length=(2**k)*tau
                        z=max(dist(X-length/2,2*length)-length/2,0)
                        assert min(gj,2*z)==gj*((q>>k)&1)
        assert max(scales)==g
    print("Scaled-bit select, shifted-grid full-scale witness and exact bit identities: PASS.")

def support(P,c):
    return max(sum(a*b for a,b in zip(v,c)) for v in P)
def plus(P,Q):
    return [tuple(a+b for a,b in zip(v,w)) for v in P for w in Q]

def toy_fan():
    # Illustrative homogeneous DAG: f1=max(c1,c2), f2=max(0,c1+c2),
    # f3=max(f1-f2,c1). Difference decomposition, not KKT full circuit.
    A1=[(1,0),(0,1)];B1=[(0,0),(1,1)]
    A3=plus(A1,[(0,0)])+plus([(1,0)],B1);B3=B1
    for c in product(range(-2,3),repeat=2):
        f1=max(c);f2=max(0,sum(c));f3=max(f1-f2,c[0])
        assert support(A1,c)==f1 and support(B1,c)==f2
        assert support(A3,c)-support(B3,c)==f3
    print("Toy support-difference DAG: exact max/subtraction identity; not universal KKT test.")

def blowup():
    n=16
    A2=5*5-n
    KA=-3*5+n
    B2=4*4-n
    assert (A2,KA,B2)==(9,1,0)
    print("16-point blowup calibration: B^2=0, A^2=9, K·A=1 (Vojta obstruction conditional).")

def hirzebruch():
    # e=2, base degree a=3, target quotient degree b=8 -> s=2.
    e,a,b=2,3,8;s=b-e*a
    assert s==2
    rel=2*b-e*a;base=2*a
    assert rel==10 and base==6 and min(rel,base)>0
    h=b+a
    assert F(s,h)+(e+1)*F(a,h)==1
    # [p:1], [u:1] gives exact projective height max as integer before log.
    p,u=5,101
    coords=[u]+[p**i for i in range(e+1)]
    assert max(coords)==max(u,p**e)==101
    print(f"F_2 surface model: (S·C,F·C)=({s},{a}), tangent degrees {rel},{base}, H-degree={h}.")
    print("F_e exact projective height fixture: max primitive homogeneous coordinates=101.")

def exceptional():
    from math import gcd
    a,b,N=3,5,10**8
    assert gcd(a,b)==1
    H=max(N*a,N*b,1);pencil=max(a,b)//gcd(a,b)
    assert H==N*pencil
    print("Plane blowup fixture: multiplicative H / pencil height = N; h_E=log N (+O(1)).")

def entropy():
    # Rare two-state diagonal likelihood ratio at p=q/2 is >2 for q<1.
    q=F(1,100);p=3*q/2
    ratio=1-q+q/p
    assert 1.5<float(ratio)<2
    lower=p*p*(float(ratio)*log(float(ratio))-float(ratio)+1)
    assert lower>0
    # Chi^2 exponent 2m versus 2-1/a for a=3 (dimensionless rate).
    assert 2-F(1,3)==F(5,3)<2
    print("Entropy red team: rare diagonal likelihood ratio positive KL; slower rate 5m/3 < 2m.")
if __name__=="__main__":
    selector();toy_fan();blowup();hirzebruch();exceptional();entropy()
    print("PASS: targeted identities; NFCR withdrawn under audited KKT, EHCD remains open.")
