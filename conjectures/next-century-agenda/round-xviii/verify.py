#!/usr/bin/env python3
"""Exact algebraic calibrations. Not a formalization or numerical proof of analytic limits."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from functools import reduce

checks = Counter()
def ck(test, section):
    assert test, section
    checks[section] += 1

def mul(p, q):
    r = [F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j] += a*b
    return r

def gamma(poly):
    n = len(poly)-1
    a = list(poly)
    out = []
    for j in range(n//2+1):
        g = a[j]
        out.append(g)
        for k in range(n-2*j+1):
            a[k+j] -= g*comb(n-2*j,k)
    ck(not any(a), "gamma reconstruction")
    return tuple(out)

def exterior(weights):
    n = len(weights)
    c = Counter()
    for mask in range(1 << n):
        sel = [weights[i] for i in range(n) if mask >> i & 1]
        w = tuple(sum(v[j] for v in sel) for j in range(len(weights[0])))
        c[(len(sel),)+w] += 1
    ck(sum(c.values()) == 2**n, "branching")
    return c

def check_sp4():
    c = exterior([(0,)]*4+[(1,)]*2)
    for parity, expected in [(0,(1,-2,0,0)), (1,(0,2,0,0))]:
        p = [sum(c[k,l] for l in range(3) if l%2==parity) for k in range(7)]
        ck(gamma(p)==expected, "Sp4 branching")
    c = exterior([(0,),(0,),(1,),(1,),(-1,),(-1,)])
    for j,expected in [(1,(0,2,-3,0)),(2,(0,0,1,0))]:
        p = [sum(c[k,l] for l in range(j,3)) for k in range(7)]
        ck(gamma(p)==expected, "Sp4 branching")
    c = exterior([(0,0),(0,0),(1,1),(-1,1),(2,0),(-2,0)])
    for j, sign, expected in [(2,0,(0,1,-2,0)),(3,1,(0,0,1,0))]:
        p = [sum(c[k,l,e] for e in range(3) if e%2==sign for l in range(j,4,2)) for k in range(7)]
        ck(gamma(p)==expected, "Sp4 branching")
        for k in range(7):
            ck(p[k]==sum(c[k,-l,e] for e in range(3) if e%2==sign for l in range(j,4,2)), "Sp4 branching")
    # Bound integral deficit on [0,1/2], using 1/c<1.
    a=F(1,2)
    upper=a*a/2+a**4/4+a+a**3/3
    ck(upper==F(131,192), "Sp4 rational energy inequality") # adjust only if arithmetic demands
    ck(upper<1, "Sp4 rational energy inequality")
    ck(6*2*a*a > a*a+1, "Sp4 rational energy inequality")
    ck(F(9,4)>F(1,4), "Sp4 rational energy inequality")
    ck(5-2*F(9,4)==F(1,2), "Sp4 rational energy inequality")

LABELS={
 (0,0):(1,-7,14,-5,0),(0,2):(0,0,1,-3,0),(1,1):(0,1,-4,4,0),
 (2,0):(0,1,-3,0,0),(2,2):(0,0,0,1,0),(3,1):(0,0,1,-2,0),(4,0):(0,0,0,1,0)}
EXPECTED={
 (0,0):(F(25,4),[F(9,64),F(19,16),F(11,4),1]),
 (0,2):(F(9,4),[F(3675,64),F(3897,16),F(225,4),3]),
 (1,1):(F(4),[36,76,44,4]),
 (2,0):(F(17,4),[F(675,64),F(777,16),F(105,4),3]),
 (2,2):(F(1,4),[F(59049,64),F(13851,16),F(891,4),9]),
 (3,1):(F(1),[0,512,160,8]),
 (4,0):(F(1,4),[F(55125,64),F(9455,16),F(415,4),5])}
TABLE={
 2:[(F(1),[0,512,160,8]),(F(9,4),[F(61635,64),F(19089,16),F(985,4),11]),
    (F(4),[3720,1852,128,-5]),(F(17,4),[F(133097,32),F(14155,8),F(91,2),-14]),
    (F(25,4),[7770,1800,0,0])],
 3:[(F(1,4),[F(57087,32),F(11653,8),F(653,2),14]),(F(1),[3066,946,38,-2]),
    (F(9,4),[F(264429,64),F(4815,16),F(-553,4),-11]),
    (F(4),[4320,20,-20,5]),(F(25,4),[4320,0,0,0])]}

def shift(p, d):
    out=[F(0)]*len(p)
    for k,c in enumerate(p):
        for i in range(k+1):
            out[i]+=c*comb(k,i)*d**(k-i)
    return out

def check_hh2():
    weights=[(0,0)]*2+[(2,0),(-2,0)]+list(product((-1,1),repeat=2))
    c=exterior(weights)
    seen={}
    for A,B in product(range(9), repeat=2):
        m=[c[k,A,B]-c[k,A+2,B]-c[k,A,B+2]+c[k,A+2,B+2] for k in range(9)]
        for v in m:
            ck(v>=0, "HH2 Weyl subtraction")
        if any(m):
            seen[A,B]=gamma(m)
    ck(seen==LABELS, "HH2 branching")
    # representation dimensions account for every exterior degree
    for k in range(9):
        n=0
        for (A,B),vec in seen.items():
            n+=(A+1)*(B+1)*sum(g*comb(8-2*j,k-j) for j,g in enumerate(vec) if 0<=k-j<=8-2*j)
        ck(n==comb(8,k), "HH2 dimension check")
    data={}
    for (A,B) in seen:
        b=F(A+1,2); c=F(B+1)
        f=(14-2*b*b-c*c)/2
        P=reduce(mul, [[b*b,1],[(b+c)**2,1],[(b-c)**2,1]])
        P=[x*(A+1)*(B+1) for x in P]
        ck((f,P)==EXPECTED[A,B], "HH2 root polynomials")
        data[A,B]=(f,P)
    # gamma1 comparison after ordering squared roots
    scalar=sorted([F(1,4),F(1,4),F(9,4)])
    for A,B in [(1,1),(2,0)]:
        b=F(A+1,2); c=F(B+1)
        ck(all(x>=y for x,y in zip(sorted([b*b,(b+c)**2,(b-c)**2]),scalar)), "HH2 gamma1")
        ck(data[A,B][0]<data[0,0][0], "HH2 gamma1")
    # exact energy-cutoff polynomials
    bounds={2:(F(4),F(4594653,1024)), 3:(F(1),F(918873,512))}
    for j,table in TABLE.items():
        cutoff, target=bounds[j]
        integral=F(0)
        breaks=sorted(set(f for key,(f,P) in data.items() if seen[key][j]))
        ck(breaks==[e for e,p in table], "HH2 cumulative breakpoints")
        for idx,(left,expected) in enumerate(table):
            P=[F(0)]*4
            for key,(f,Q) in data.items():
                if f<=left:
                    P=[x+seen[key][j]*y for x,y in zip(P,shift(Q,left-f))]
            ck(P==expected, "HH2 shifted density")
            if idx+1<len(table):
                width=table[idx+1][0]-left
                if any(x<0 for x in P):
                    ck(P[0]+sum(min(F(0),v)*width**k for k,v in enumerate(P) if k)>0, "HH2 interval positivity")
                else:
                    ck(P[0]>=0 and any(P), "HH2 interval positivity")
                if left<cutoff:
                    span=min(width,cutoff-left)
                    integral+=sum(v*span**(k+1)/F(k+1) for k,v in enumerate(P))
            else:
                ck(all(v>=0 for v in P) and P[0]>0, "HH2 infinite tail positivity")
        ck(integral==target, "HH2 exact cumulative mass")
        ck(all(seen[key][j]>=0 for key,(f,_) in data.items() if f<cutoff), "HH2 initial packet positivity")
    zeta_scaled=[F(1,6),F(1,90),F(1,945),F(1,9450)] # zeta(2k+2)/pi^(2k+2)
    jp=[F(4*factorial(2*k+1),2**(2*k+2))*z for k,z in enumerate(zeta_scaled)]
    jm=[p*(1-F(1,2**(2*k+1))) for k,p in enumerate(jp)]
    ck(jp==[F(1,6),F(1,60),F(1,126),F(1,120)], "HH2 hyperbolic moments")
    ck(jm==[F(1,12),F(7,480),F(31,4032),F(127,15360)], "HH2 hyperbolic moments")
    for j,ex in [(2,F(12969973,322560)),(3,F(31009667,161280))]:
        loss=F(0)
        for key,(f,Q) in data.items():
            A,B=key; g=seen[key][j]
            if A%2==0 and g>0: loss+=g*sum(x*y for x,y in zip(Q,jm))
            if A%2 and g<0: loss-=g*sum(x*y for x,y in zip(Q,jp))
        ck(loss==ex, "HH2 total negative correction")
        ck(loss<bounds[j][1], "HH2 total negative correction")

def det(M):
    a=[list(map(F,row)) for row in M]
    sign=1; out=F(1)
    for i in range(len(a)):
        pivot=next((j for j in range(i,len(a)) if a[j][i]),None)
        if pivot is None:return F(0)
        if pivot!=i:a[i],a[pivot]=a[pivot],a[i];sign=-sign
        d=a[i][i];out*=d
        for j in range(i+1,len(a)):
            c=a[j][i]/d
            for k in range(i,len(a)):a[j][k]-=c*a[i][k]
    return sign*out

def check_lattice():
    # Coordinates a12,a13,a14,a23,a24,a34.
    def rows(v,l):
        a,b,c,d,e,f=v
        return d+l*c,(a-b)+l*(f-b+e)+l*l*e
    alpha=(1,1,0,0,0,1)
    # Coefficients of the equations over Q[lambda]; exact kernel rank 1.
    ck(rows(alpha,F(7,11))==(0,0), "Hodge lattice")
    equations=[[0,0,0,1,0,0],[0,0,1,0,0,0],[1,-1,0,0,0,0],[0,-1,0,0,1,1],[0,0,0,0,1,0]]
    ck(det([[r[i] for i in (0,2,3,4,5)] for r in equations])!=0, "Hodge lattice")
    for q in range(1,41):
        for p in range(1,2*q+1):
            l=F(p,q)
            v1=(0,0,q,-p,0,0)
            v2=(-p,0,0,0,0,q)
            v3=(-p*(q+p),0,0,0,q*q,0)
            for v in (alpha,v1,v2,v3):
                ck(rows(v,l)==(0,0), "Hodge rational approximate kernel")
            minor=[[v[i] for i in (1,2,5,4)] for v in (alpha,v1,v2,v3)]
            ck(det(minor)==q**4, "Hodge independent near-Hodge vectors")
    # Pfaffian for both polarizations.
    for a,b,c,d,e,f in [(1,0,0,0,0,1),alpha]:
        ck(a*f-b*e+c*d==1,"principal polarization")
    # Exact rational residuals from truncations; finite exercises, not the existence of the Liouville sequence.
    for lnum,lden in [(123,100),(101,100),(411,230)]:
        for q in [10,100,1000]:
            p=lnum*q//lden
            l=F(lnum,lden); lp=F(p,q)
            ck(rows((0,0,q,-p,0,0),l)[0]==q*(l-lp),"Hodge residuals")
            ck(rows((-p,0,0,0,0,q),l)[1]==q*(l-lp),"Hodge residuals")
            ck(rows((-p*(q+p),0,0,0,q*q,0),l)[1]==q*q*(l-lp)*(1+l+lp),"Hodge residuals")

def check_semigroup():
    # finite conductor example with genuine index/holes: S generated by (2,0),(0,3),(3,3),(0,5)
    # gp = Z^2; prove a uniform translated lattice orthant by explicit decompositions.
    gens=[(2,0),(0,3),(3,3),(0,5)]
    # parity x controls use of (3,3); all y>=8 are in <3,5>.
    for x,y in product(range(25), repeat=2):
        X,Y=x+3,y+11
        v=X%2
        u=(X-3*v)//2
        reps=[(a,b) for a in range(Y//3+1) for b in range(Y//5+1) if 3*a+5*b==Y-3*v]
        ck(u>=0 and bool(reps), "semigroup translated saturation")
        a,b=reps[0]
        ck((2*u+3*v,3*a+3*v+5*b)==(X,Y), "semigroup translated saturation")
    # a distinct rank-index factor, S=(2N)x(3N); index 6, degree cutoff uses x+y.
    for R in range(1,70):
        count=sum((R-2*a)//3+1 for a in range(R//2+1))
        direct=sum(1 for x in range(R+1) for y in range(R-x+1) if x%2==0 and y%3==0)
        ck(count==direct, "cycle density rank/index")

def check_complexity():
    for n in range(2,101):
        # Euler formula and primitive middle rank.
        chi=4*sum(comb(n+1,n-1-i)*(-4)**i for i in range(n))
        b=(3**(n+1)+3*(-1)**(n-1))//4
        ck(chi==n+(-1)**(n-1)*b, "quartic Euler characteristic")
        ck(b>0, "quartic primitive rank")

if __name__=="__main__":
    check_sp4();check_hh2();check_lattice();check_semigroup();check_complexity()
    for k,v in sorted(checks.items()): print(f"{k}: {v} exact assertions")
    print(f"PASS: {sum(checks.values())} exact assertions; analytic proofs are separate.")
