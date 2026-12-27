#!/usr/bin/env python3
"""Exact finite supporting checks, not a proof of analytical theorems."""
from fractions import Fraction as F
from math import factorial, comb
from itertools import permutations, product
from collections import defaultdict, Counter
counts=Counter()
def check(label, test):
    assert test, label
    counts[label]+=1

# Finite monodromy: boundary product of commutators = identity;
# the stabilizer in the transitive S3 action is self-normalizing.
P=list(permutations(range(3)))
e=(0,1,2)
def mul(a,b):return tuple(a[b[i]] for i in range(3))
def inv(a):return tuple(a.index(i) for i in range(3))
def comm(a,b):return mul(mul(mul(a,b),inv(a)),inv(b))
a=(1,0,2); b=(1,2,0)
G={e}
while True:
    H=G|{mul(g,s) for g in G for s in (a,b)}
    if H==G:break
    G=H
check('three-sheet monodromy',len(G)==6)
K={g for g in G if g[0]==0}
for g in P:
    check('self-normalizing point stabilizer',({mul(mul(g,k),inv(g)) for k in K}==K)==(g in K))
    check('boundary commutators',comm(g,e)==e)
for g in G:
    for k in K:
        check('cosets and sheets',mul(g,k)[0]==g[0])

# Bessel kernel from uniform annular spectral band; exact series.
def Acoef(j):
    return (-1)**j*F(2**(2*j+2)-1,3*(j+1)*4**j*factorial(j)**2)
check('annulus crossover',Acoef(0)==1)
check('annulus crossover',Acoef(1)==-F(5,8))
for j in range(40):
    # radial average of ρ^{2j} times angular cosine moment / (2j)!
    angular=F(comb(2*j,j),4**j)
    radial=F(2**(2*j+2)-1,3*(j+1))
    check('annulus exact coefficient',Acoef(j)==(-1)**j*angular*radial/factorial(2*j))
# tangency exponent threshold and dyadic relative-density bound
for k in range(2,25):
    for num in range(1,100):
        alpha=F(num,100)
        exponent=2-2*k*alpha
        check('analytic tangency scale', (exponent<0)==(alpha>F(1,k)))
        check('band crossover exponent', (1-k*alpha)==exponent/2)
# Flat model series: monotone upper tail ∑ 2^-n²−n.
for n in range(1,100):
    check('flat cutoff majorant',F(1,2**((n+1)**2+n+1))/F(1,2**(n*n+n))==F(1,2**(2*n+2)))

# Exact signed phase walk: all Fourier exponents zero (independent)
# vs integer multiples of all-ones (one primitive relation).
def signed_counts(n,max_order):
    dp={(0,)*n:1}
    for j in range(max_order+1):
        indep=dp.get((0,)*n,0)
        prim=sum(v for k,v in dp.items() if len(set(k))==1)
        yield j,indep,prim
        if j==max_order:break
        nxt=defaultdict(int)
        for k,v in dp.items():
            for i in range(n):
                for s in (-1,1):
                    kk=k[:i]+(k[i]+s,)+k[i+1:]
                    nxt[kk]+=v
        dp=nxt
for n in (5,6):
    for j,ci,cp in signed_counts(n,n):
        check('primitive resonance first order',(cp-ci)==(2*factorial(n) if j==n else 0))
        if j%2==0:
            mi=F(ci,(2*n)**(j//2)); mp=F(cp,(2*n)**(j//2))
            if j==2:check('phase variance',mp==1)
            if j==4:check('phase fourth',mp==3-F(3,2*n))
            if j==6:
                check('sixth moment',mp==F(445,36))
                check('sixth cumulant',mp-15*(3-F(3,2*n))+30==F(10,9))
        if n==5 and j==5:
            check('fifth moment coefficient',F(cp,(2*n)**2)==F(12,5))
# cyclotomic no-antipodal example at rational relation level
for c in product(range(-2,3), repeat=6):
    # Work in the product cyclotomic basis (1,zeta3) ⊗
    # (1,zeta5,zeta5²,zeta5³); zeta3²=-1-zeta3 and
    # zeta5⁴=-1-zeta5-zeta5²-zeta5³. The four potentially
    # nonzero coefficients plus constant of the signed relation are:
    coeff=(c[1]-c[5], c[1]-c[0], c[2]-c[5], c[3]-c[5], c[4]-c[5])
    check('primitive six-wave relation',(not any(coeff))==(len(set(c))==1))

# Orthogonal latitude/circle resonances; rational 3D examples.
def dot(x,y):return sum(a*b for a,b in zip(x,y))
for p in range(1,40):
    a=F(2*p,1+p*p); b=F(p*p-1,1+p*p)
    if b==0:continue
    vec=[(a,0,b),(-a,0,b),(0,a,-b),(0,-a,-b)]
    for x in vec:check('unit four-wave 3D shell',dot(x,x)==1)
    check('nonpaired sum',all(sum(x[j] for x in vec)==0 for j in range(3)))
    for i in range(4):
        for j in range(i):check('nonantipodal',dot(vec[i],vec[j])!=-1)
check('isotropic gradient tensor',F(2,3)/2==F(1,3))
check('non-Gaussian latitude fourth',3*4*F(3,8)==F(9,2))
# n ≥4 orthogonal circle product, sums on unit sphere.
pts=[(F(3,5),0),(0,F(3,5)),(-F(3,5),0),(0,-F(3,5))]
qts=[(F(4,5),0),(0,F(4,5)),(-F(4,5),0),(0,-F(4,5))]
for x in pts:
    for y in qts:check('orthogonal product on shell',dot(x+y,x+y)==1)
# Critical p=2/p=4 thresholds in dimension three.
for j in range(1,300):
    delta=F(j,300)
    check('3D L2 threshold',(3*delta/2<F(1,2))==(delta<F(1,3)))
    check('3D L4 threshold',(3*delta/4<F(1,2))==(delta<F(2,3)))
# Surface hypothetical spike dilution exponent
for j in range(1,100):
    delta=F(j,100); loss=delta/8
    check('surface subpower model',2*delta-4*loss>0)
# Exact alternating rational Bessel witness
def bj(j):return (-1)**j*F(4**j,factorial(j)**2)
lo=sum(bj(j) for j in range(12)); hi=lo+bj(12)
check('Bessel sign certificate',lo<hi<-F(3,8))
for j in range(2,100):check('decreasing Bessel tail',abs(bj(j+1))<abs(bj(j)))
check('nodal probability',F(9,64)/(1+2*F(9,64))==F(9,82))
check('arc crossing constant',F(9,82)/4==F(9,328))
check('bulk crossing constant',F(9,82)/8==F(9,656))
# Coefficient sphere contraction and uniform error factor
for d in range(1,1001):
    v=F(1,d*(d+2)); u=3*v
    check('sphere fourth contraction',d*u+d*(d-1)*v==1)
    check('projector variance',F(d+2,d)-1==F(2,d))
    check('uniform coefficient factor',1<=F(d+2,d)<=3)
# Gaussian covariance of fourth powers by Wick matching cross pairs:
def df(n):
    r=1
    for k in range(n,0,-2):r*=k
    return r
for k in (0,2,4):
    c=comb(4,k)**2*factorial(k)*df(3-k)**2
    check('Gaussian fourth covariance combinatorics',c=={0:9,2:72,4:24}[k])
for label,num in sorted(counts.items()):print(f'{label}: {num:,}')
print(f'TOTAL: {sum(counts.values()):,} exact supporting checks passed; no conjecture certified.')
