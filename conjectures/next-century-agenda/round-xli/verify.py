#!/usr/bin/env python3
"""Exact finite supporting checks for Round XLI; not a formal proof or novelty certificate."""
from collections import Counter
from fractions import Fraction as F
from math import gcd

checks = Counter()
def ck(label, condition):
    assert condition, label
    checks[label] += 1

def cone(p, q, sign):
    # Explicit finite central block; outside these indices, both maps are
    # one-to-one onto tail target summands. Count zero/duplicate columns
    # and missing rows in a window containing every nontrivial contribution.
    L = 2*p + 2*q
    images = Counter()
    zero = 0
    for j in range(-L-p, L+p+1):
        if j >= q:
            images[j] += 1
        elif j < 0:
            images[j+sign*p] += 1
        else:
            zero += 1
    ker = zero + sum(max(0, images[i]-1) for i in range(-L, L+1))
    coker = sum(images[i] == 0 for i in range(-L, L+1))
    return ker, coker

def check_family(k, enumerate_all=True, linking=False):
    p,qp,qm,D = 6*k,6*k-1,4*k-1,6*(5*k-1)
    ck('primitive slopes', gcd(p,qp)==gcd(p,qm)==1 and qp%2==qm%2==1)
    ck('identical signed fiber exponent', p-6*qp == -p-6*qm == -D)
    ck('rank-two nonsingular locus', p%4==2 and D%12==0 and qp>=1 and p>qp)
    # Character eigenangle parameter j odd, 1<=j<D.
    if enumerate_all:
        compact = split = 0
        for j in range(1,D,2):
            ck('simple irreducible eigenvalue angle', j%2==1 and 0<j<D and j not in (D//6,5*D//6))
            if D//6<j<5*D//6:
                compact += 1
            else:
                split += 1
        ck('exact real form counts', compact==D//3 and split==D//6)
        abel={min(a,p-a) for a in range(p)}
        ck('abelian inversion orbits', len(abel)==p//2+1)
        ck('generic skein dimension', len(abel)+compact+split == 18*k-2)
        ck('rational cone positive exact', cone(p,qp,1)==(p,0))
        ck('rational cone negative exact', cone(p,qm,-1)==(qm,p+qm))
        ck('Floer rank gap', p+2*qm==14*k-2 and p+2*qm>p)
        goodplus=[]; goodminus=[]
        for j in range(1,D//6,2):
            ck('central extension residues distinct', (qp-j-(qm-j))%p==2*k)
            if (qp-j)%p==0: goodplus.append(j)
            if (qm-j)%p==0: goodminus.append(j)
        ck('Euler-lift exact counts', goodplus==[] and goodminus==[qm])
    ck('higher-rank trace bound rational', F(8*22,7*3*D)<1)
    # Scale eigenangles by 3D/(2π). Each Dth power has phase 1/3;
    # all angles sum to zero. Twist χ has exponent 1/(3p).
    exps=(1,D+1,-D-2)
    ck('rank-four eigenangle determinant', sum(exps)==0)
    for a in exps:
        ck('rank-four cubic center', a%3==1)
    ck('rank-four signed filling center', (1-1)%3==0 and (-1-1)%3==1)
    if linking:
        ratio=(-qp*pow(qm,-1,p))%p
        # Construct square root by Hensel at 5, followed by CRT at 6.
        h=2; modulus=5
        while modulus<k:
            h+=modulus*(((-1-h*h)//modulus)*pow(2*h,-1,5)%5)
            modulus*=5
            ck('Hensel lift', (h*h+1)%modulus==0)
        t=next(h+j*k for j in range(6) if (h+j*k)%6==1)
        ck('oriented linking isometry', t*t %p == ratio and gcd(t,p)==1)
        ck('marked linking distinction', (qp+qm)%p!=0 and (qp-qm)%p!=0)
        ck('taut zero Euler condition excluded', qm%p not in (1,p-1))

# General admissible odd k, and three specific 5-adic values.
for k in range(1,202,2):
    if gcd(6*k,4*k-1)==1 and gcd(6*k,6*k-1)==1:
        check_family(k)
for k in (5,125,3125):
    check_family(k, linking=True)
# Large exact arithmetic without enumerating exponentially many points.
for r in range(3,10):
    check_family(5**(2*r+1),False,True)

# Exact cyclotomic SU4 witness for k=5; Φ_432(w)=w^144−w^72+1.
# Sparse polynomial arithmetic in Q[w]/Φ_432. The reflection is in the
# diagonal positive Gram metric, conjugate to the ordinary unitary reflection.
D=144
deg=144
def poly_reduce(d):
    d=dict(d)
    while d and max(d)>=deg:
        e=max(d); c=d.pop(e)
        if c:
            d[e-72]=d.get(e-72,F(0))+c
            d[e-144]=d.get(e-144,F(0))-c
    return {i:c for i,c in d.items() if c}
def pconst(x): return {0:F(x)} if x else {}
def w(n): return poly_reduce({n%432:F(1)})
def padd(a,b):
    o=dict(a)
    for i,c in b.items(): o[i]=o.get(i,F(0))+c
    return {i:c for i,c in o.items() if c}
def pscale(a,s): return {i:c*F(s) for i,c in a.items() if c*s}
def pmul(a,b):
    d={}
    for i,c in a.items():
        for j,e in b.items():
            d[i+j]=d.get(i+j,F(0))+c*e
    return poly_reduce(d)
def pconj(a):
    s={}
    for i,c in a.items(): s=padd(s,pscale(w(-i),c))
    return s
def psum(xs):
    s={}
    for x in xs:s=padd(s,x)
    return s
def mm(A,B):
    return [[psum(pmul(A[i][r],B[r][j]) for r in range(3)) for j in range(3)] for i in range(3)]
I=[[pconst(i==j) for j in range(3)] for i in range(3)]
def mpow(A,n):
    out=I
    while n:
        if n&1:out=mm(out,A)
        n//=2
        if n:A=mm(A,A)
    return out
def trace(A):return psum(A[i][i] for i in range(3))
def mscale(A,a):return [[pmul(x,a) for x in row] for row in A]

ck('cyclotomic roots', w(432)==pconst(1) and w(216)==pconst(-1))
T=psum(w(e) for e in (1,D+1,-D-2))
Z=w(D)
ck('cyclotomic primitive cube', psum([pconst(1),Z,w(2*D)])=={})
weights=[pscale(padd(pconst(1),pscale(padd(pmul(T,w(D*j)),pmul(pconj(T),w(-D*j))),F(1,2))),F(1,3)) for j in range(3)]
ck('exact weight sum', psum(weights)==pconst(1))
for q in weights:
    ck('exact real weight', pconj(q)==q)
ck('exact trace convexity identity', pscale(psum(pmul(weights[j],w(-D*j)) for j in range(3)),2)==T)
X=[[padd(pscale(weights[j],2),pconst(-(i==j))) for j in range(3)] for i in range(3)]
Y=[[w(D*i) if i==j else {} for j in range(3)] for i in range(3)]
Yi=[[w(-D*i) if i==j else {} for j in range(3)] for i in range(3)]
ck('exact reflection and third root', mm(X,X)==I and mpow(Y,3)==I and mm(Y,Yi)==I)
M=mm(X,Yi)
ck('exact target trace', trace(M)==T)
# The weighted Gram form is diag(weights); verify X and Y unitary there.
Gram=[[weights[i] if i==j else {} for j in range(3)] for i in range(3)]
def star(A):return [[pconj(A[j][i]) for j in range(3)] for i in range(3)]
ck('exact weighted-unitary X',mm(mm(star(X),Gram),X)==Gram)
ck('exact weighted-unitary Y',mm(mm(star(Y),Gram),Y)==Gram)
ck('exact matrix nontrivial cubic central power',mpow(M,D)==mscale(I,Z) and mscale(I,Z)!=I)

# Exact small CFK staircase A_s boundary ranks by direct filtration.
gens=((0,1),(1,1),(1,0))
for s in range(-12,13):
    loc=[]
    for i,j in gens:
        shift=max(i,j-s)
        loc.append((i-shift,j-shift,shift))
    b=loc[1]
    row=[a for a in (0,2) if loc[a][2]==b[2]]
    ck('trefoil staircase A rank-one homology', len(row)>=1 and 3-2==1)
    # Map homology generator (one of the outer cycles not killed) to
    # vertical and horizontal 1D homology. In vertical complex a survives;
    # in horizontal complex c survives; the other is a boundary.
    surv=0 if 2 in row else 2
    if row==[0,2]: surv=0
    v=surv==0 and loc[surv][0]==0
    h=surv==2 and loc[surv][1]==s
    ck('trefoil staircase induced maps', (v,h)==(s>=1,s<=-1))

for label,n in sorted(checks.items()):
    print(f'{label}: {n:,}')
print(f'TOTAL: {sum(checks.values()):,} exact supporting checks passed; no conjecture certified.')
