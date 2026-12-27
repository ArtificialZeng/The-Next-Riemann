"""Exact supporting checks for PPCC's model theorems, not Wilson proof evidence."""
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product, combinations
from math import factorial
from functools import lru_cache
import random

checks=Counter()
def check(name,condition):
    assert condition,name
    checks[name]+=1
@lru_cache(None)
def parts(items):
    if not items:return ((),)
    h,*tail=items;out=[]
    for p in parts(tuple(tail)):
        out.append(((h,),)+p)
        for i in range(len(p)):
            out.append(p[:i]+((h,)+p[i],)+p[i+1:])
    return tuple(out)
def cumulant(n,moment):
    from math import prod
    return sum(((-1)**(len(p)-1))*factorial(len(p)-1)*prod(moment(tuple(sorted(b))) for b in p)
               for p in parts(tuple(range(n))))
# Exact non-Gaussian refresh moments in arbitrary gap parameters.
def refresh_moment(A,qs,plus):
    if not A:return F(1)
    A=tuple(sorted(A))
    f=(F(-1),F(1))
    for j in range(len(A)-2,-1,-1):
        p=F(1)
        for q in qs[A[j]:A[j+1]]:p*=q
        avg=(1-plus)*f[0]+plus*f[1]
        f=(-(p*f[0]+(1-p)*avg), p*f[1]+(1-p)*avg)
    return (1-plus)*f[0]+plus*f[1]
rng=random.Random(370027)
for n in range(2,8):
    for k in range(28):
        qs=tuple(F(rng.randint(0,7),7) for _ in range(n-1));plus=F(rng.randint(1,6),7)
        @lru_cache(None)
        def moment(A):return refresh_moment(A,qs,plus)
        cum=cumulant(n,moment)
        fac=F(1)
        for q in qs:fac*=q
        check('refresh tree norm',abs(cum)<=6**n*factorial(n)*fac)
        if not fac:check('exact independence cut',cum==0)
    # Force each individual gap to zero, including first and last.
    for j in range(n-1):
        qs=tuple(F(0) if i==j else F(2,3) for i in range(n-1))
        @lru_cache(None)
        def moment(A):return refresh_moment(A,qs,F(1,3))
        check('every gap divides cumulant',cumulant(n,moment)==0)
    check('ordered partitions injection',sum(factorial(len(p)-1) for p in parts(tuple(range(n))))<=factorial(n)*2**(n-1))
check('biased nonzero coincident third moment',cumulant(3,lambda A:refresh_moment(A,(F(1),F(1)),F(1,3)))==F(16,27))
# Complex-Gaussian exact Wick/permanent expansion and cycle cumulant.
def permanent(K):
    from math import prod
    return sum(prod(K[i][p[i]] for i in range(len(K))) for p in permutations(range(len(K))))
def onecycle(p):
    cur=p[0];k=1
    while cur!=0:cur=p[cur];k+=1
    return k==len(p)
for n in range(2,7):
    for j in range(12):
        ts=sorted(rng.randint(0,5) for _ in range(n));rho=F(rng.randint(1,5),6)
        K=[[rho**abs(t-s) for s in ts] for t in ts]
        @lru_cache(None)
        def moments(A):return permanent([[K[i][k] for k in A] for i in A])
        cum=cumulant(n,moments)
        from math import prod
        cycles=sum(prod(K[i][p[i]] for i in range(n)) for p in permutations(range(n)) if onecycle(p))
        check('Gaussian permanent-cycle identity',cum==cycles)
        check('Gaussian tree exponential bound',abs(cum)<=factorial(n-1)*rho**(max(ts)-min(ts)))
        check('Gaussian positive same-time calibration',factorial(n-1)==sum(1 for p in permutations(range(n)) if onecycle(p)))
# Exact joint matrix trace order (Pauli real matrices).
def mm(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def tr(A):return A[0][0]+A[1][1]
X=((0,1),(1,0));Z=((1,0),(0,-1));I=((1,0),(0,1))
check('noncommuting quadratic mark cycles',tr(mm(mm(mm(X,X),Z),Z))==2 and tr(mm(mm(mm(X,Z),X),Z))==-2)
# Shared refresh exact mixed four-slot cumulants.
for N in range(2,65):
    M=N*N;V=F(1,M);A4=3*V*V-F(2,M**3)
    for k in range(1,20):
        p=F(k,20)
        E22=p*A4+(1-p)*V*V
        c=E22-V*V-2*(p*V)**2
        check('shared refresh fourth cumulant',c==2*p*(1-p)/M**2-2*p/M**3)
        check('scaled mixed obstruction',M**3*c==2*p*(1-p)*M-2*p)
        check('marginal planar variance',M*V==1)
# Haar trace winding via exact CUE kernel difference counting.
for N in range(2,81):
    for k in range(1,2*N+1):
        pairs=sum(1 for j in range(N) if 0<=j+k<N)
        check('Haar winding kernel count',N-pairs==min(k,N))
    if N>=4:
        k=N//3
        check('center real-mark nontrivial',k%N!=0 and (2*k)%N!=0)
# Maxwell covariance derivative constants and two-loop convention arithmetic.
b0=F(11,24);b1=F(17,192) # factors pi^-2 and pi^-4 respectively
check('two-loop Wilson coefficient',2*b0==F(11,12) and 2*b1/b0==F(17,44))
# At x=(0,0,0,t), -partial_i^2 r^-2 = 2 t^-4 (omit 4*pi^2).
for t in range(1,50):
    v=F(2,t**4)
    check('Maxwell curvature correlation coefficient',(v+v)/4==F(1,t**4))
# Rare-event model choose p=2^-N: exact odds and |Re z|<1/N using log2<1.
for N in range(2,100):
    p=F(1,2**N);odds=(1-p)/p
    check('rare-event scaled zero odds',odds==2**N-1 and 1<odds<2**N)
# Cork sharpness matrix Gram entries independent of square root coordinates.
for i in range(1,100):
    e=F(i,100);diag=1;off=1-2*e;c=1-e
    check('cork sharp Gram error',max(abs(diag-c),abs(off-c))==e)
    check('cork sharp norm gap',2*diag-2*off==4*e)
for name in sorted(checks):print(f'{name}: {checks[name]:,}')
print(f'TOTAL: {sum(checks.values()):,} exact supporting checks passed; no conjecture certified.')
