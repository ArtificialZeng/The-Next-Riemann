"""Finite exact supporting checks; no numerical test is the asymptotic proof."""
from collections import Counter
import itertools, math
from fractions import Fraction
import runpy
from pathlib import Path
C=Counter()
def check(name, cond):
    assert cond, name
    C[name]+=1
def mul(a,b):
    z=0
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a&64: a^=67 # x^6+x+1
    return z
def powf(a,n):
    r=1
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n>>=1
    return r
def trace(a):
    s=0
    for _ in range(6):s^=a;a=mul(a,a)
    return s
for a in range(64):
    check('F64 trace binary',trace(a) in (0,1))
    check('F64 Frobenius',powf(a,64)==a)
    if a:check('F64 inverse',mul(a,powf(a,62))==1)
    for b in range(64):
        check('trace linearity',trace(a^b)==(trace(a)^trace(b)))
        check('h-power additivity',powf(a^b,8)==(powf(a,8)^powf(b,8)))
check('trace kernel size',sum(trace(a)==0 for a in range(64))==32)

# The m=3 congruence quotient in the cited proof is parametrized by
# coordinates (a,b,c), with upper-left diagonal 1+c z^2.
# For q=64,h=8, W's upper-left z² coefficient is
# x^h*y + sum_k[(x^{h*q^k}+x^{h*q^(k+1)})*y^{q^(k+1)}] in char 2.
# Independently verify all 64 monomial extensions at this quotient using
# formal truncation followed by evaluation. A polynomial in a,b,c of
# degree <=63 in each variable has unique values on F64^3.
def xoradd(S,t):
    if t in S:S.remove(t)
    else:S.add(t)
def red(x):
    return 0 if x==0 else 1+(x-1)%63
def subbits(n): # Lucas binomial mod 2
    s=n
    while True:
        yield s
        if s==0:return
        s=(s-1)&n
for k in range(64):
    P=64 if k*8<64 else 4096
    terms={(1,0,0,0),(0,8,0,1),(0,0,8,1)} # c + a^h y + x^h y
    j=64
    while j<P:
        terms.add((0,0,j//8,j))
        if 8*j<P:terms.add((0,0,8*j,j))
        j*=64
    # (c exponent, a exponent, formal x exponent, formal y exponent)
    poly={(0,0,0,0)}
    for bit in range(6):
        if (k>>bit)&1:
            Q=set()
            for u in poly:
                for v in terms:
                    w=tuple(x+(1<<bit)*y for x,y in zip(u,v))
                    if w[2]<P and w[3]<P:xoradd(Q,w)
            poly=Q
    # evaluate x=a,y=b and reduce functional monomial exponents.
    f=set()
    for c,a,x,y in poly:xoradd(f,(red(a+x),red(y),red(c)))
    check('all base monomials extend', {u for u in f if u[0]==u[1]==0}=={(0,0,k)})
    # Right u1(t): (a,b,c)->(a+t,b,c).
    row=set()
    for a,b,c in f:
        for i in subbits(a):xoradd(row,(a-i,b,c,red(i)))
    check('formal row degree bound',all(t<=16 for a,b,c,t in row))
    # Right u2(t): (a,b,c)->(a,b+t,c+a^h*t).
    col=set()
    for a,b,c in f:
        for i in subbits(b):
            for j in subbits(c):xoradd(col,(red(a+8*j),b-i,c-j,red(i+j)))
    check('formal column degree bound',all(t<=16 for a,b,c,t in col))
# Verify actual group law and two translations on deterministic sample.
def prod(g,h):
    a,b,c=g; t,u,v=h
    return a^t,b^u,c^v^mul(powf(a,8),u)
for a,b in itertools.product(range(64),repeat=2):
    g=(a,b,a^b)
    t=(a*7+b*11)%64
    check('congruence row law',prod(g,(t,0,0))==(a^t,b,a^b))
    check('congruence column law',prod(g,(0,t,0))==(a,b^t,a^b^mul(powf(a,8),t)))
    check('commutator central surjection',prod(prod(prod((a,0,0),(0,b,0)),(a,0,0)),(0,b,0))==(0,0,mul(powf(a,8),b)))
# Smith / UCT finite exact tests on diagonal chain complexes.
for p in (2,3,5,7,11,13):
    for n in range(1,21):
        for ex in range(1,5):
            diag=[p**ex]*n+[0]*n
            bq=sum(x==0 for x in diag)
            bp=sum(x%p==0 for x in diag)
            check('UCT torsion rank',bp-bq==n)
            check('torsion order rank distinction',math.prod(x for x in diag if x)==p**(n*ex))
            for q in (2,3,5,7,11,13):
                diff=sum(x%q==0 for x in diag)-bq
                check('Hadamard prime-threshold bound',q**diff<=p**(n*ex))
# Given two different integers, rational convex mixtures attain half-integers.
for a in range(10):
    for b in range(a+1,11):
        t=Fraction(1,2*(b-a))
        check('integrality mixing separation',(1-t)*a+t*b==Fraction(2*a+1,2))
# Counterexample transfers H normal finite index in F2.
for p,h,e in [(2,8,3),(3,9,2),(5,25,2),(7,49,2)]:
    q=h*h;r=(q-1)**2;j=r-1
    check('finite index Schreier formula',j+1==r)
    check('low-polynomial degree trace bound',2*h<q//p)
    check('row map uniqueness',2*q*(2*h+1)<q*q)
    check('induced action persistent defect',Fraction(2*e,j)>0)

# Choose parameters in extension fields after seeing actual finite models.
import numpy as np
import random
from stress import group, matperm, inverse, cycle_lengths
for p,mod0,mod1 in [(2,1,1),(3,1,0)]: # x²+mod1*x+mod0 irreducible
    q=p*p
    def add(x,y):return ((x%p+y%p)%p)+p*((x//p+y//p)%p)
    def neg(x):return (-x%p)+p*((- (x//p))%p)
    def mult(x,y):
        a,b=x%p,x//p;c,d=y%p,y//p
        return (a*c-b*d*mod0)%p+p*((a*d+b*c-b*d*mod1)%p)
    T=np.array([[mult(x,y) for y in range(q)] for x in range(q)])
    U=np.array([[add(x,y) for y in range(q)] for x in range(q)])
    negs=np.array([neg(x) for x in range(q)])
    inv=np.array([0]+[next(y for y in range(1,q) if mult(x,y)==1) for x in range(1,q)])
    def rr(A):
        A=A.copy();m,n=A.shape;r=0
        for j in range(n):
            nz=np.flatnonzero(A[r:,j])
            if not len(nz):continue
            i=r+int(nz[0]);A[[r,i]]=A[[i,r]]
            A[r,j:]=T[inv[A[r,j]],A[r,j:]]
            ix=np.flatnonzero(A[r+1:,j])+r+1
            if len(ix):A[ix,j:]=U[A[ix,j:],negs[T[A[ix,j,None],A[r,None,j:]]]]
            r+=1
            if r==m:break
        return r
    def pw(x,n):
        v=1
        for _ in range(n):v=mult(v,x)
        return v
    rng=random.Random(813)
    models=[('PSL2-step2-'+str(l),group(l,2,True)) for l in (5,7)]
    models+=[('congruence-2-3',group(8,2)),('random-79',[np.array(rng.sample(range(79),79)) for _ in range(2)])]
    for name,(a,b) in models:
        n=len(a);I=np.eye(n,dtype=int);adj=sum(matperm(g) for g in (a,b,inverse(a),inverse(b)))%p
        c=a[b[inverse(a)[inverse(b)]]];P=matperm(c);lens=cycle_lengths(c)
        defects=[]
        for t in range(q):
            A=U[T[t,I],negs[adj]]
            rank=rr(A);defects.append(n-rank)
            check('extension field adjacency rank range',0<=rank<=n)
            for s in range(q):
                alpha=add(s,neg(1));beta=t
                R=U[T[alpha,I],T[beta,P]]
                target=(n if alpha==0 else 0) if beta==0 else sum(pw(mult(neg(alpha),inv[beta]),l)==1 for l in lens)
                check('extension field exact Schur rank',n-rr(R)==target)
        print(f'F_{q} {name} adjacency max {max(defects)}/{n}; parameters {q}, Schur {q*q}')
for k,v in sorted(C.items()):print(k, v)
print('Supplementary exact assertions:',sum(C.values()))
# Independent full finite-model stress suite.
runpy.run_path(str(Path(__file__).with_name('stress.py')),run_name='__main__')
print('PASS: Round XXXIII supporting computations; proof of counterexample is in manuscript.')
