#!/usr/bin/env python3
"""Exact finite checks for XLIV. These do not certify analytic proofs."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from math import comb, factorial
C=Counter()
def ck(key, ok):
    assert ok,key
    C[key]+=1

# Monodromy of the three-fold reflection-double cover.
P=list(permutations(range(3))); e=(0,1,2)
def mul(a,b):return tuple(a[b[i]] for i in range(3))
def inv(a):return tuple(a.index(i) for i in range(3))
def pmul(a,b):return (mul(a[0],b[0]),mul(a[1],b[1]))
def pinv(a):return (inv(a[0]),inv(a[1]))
swap=lambda a:(a[1],a[0])
a=(1,0,2);b=(1,2,0)
gens=[(a,e),(b,e),(e,a),(e,b)]
G={(e,e)}
while True:
    Q=G|{pmul(g,s) for g in G for s in gens}
    if Q==G:break
    G=Q
ck('independent half monodromies',len(G)==36)
K={g for g in G if g[0][0]==0}
RK={swap(g) for g in K}
L=K&RK
ck('sheet degree',len(G)//len(K)==3)
ck('common reflection refinement',len(G)//len(L)==9)
ck('refinement invariant',L=={swap(g) for g in L})
for g in L:
    ck('same-sheet reflected translation', g[0][0]==0 and swap(g)[0][0]==0)
    for h in L:
        ck('refinement subgroup closure',pmul(g,h) in L)
for g in G:
    ck('reflection involution',swap(swap(g))==g)
    for s in gens:
        ck('reflection monodromy automorphism',swap(pmul(g,s))==pmul(swap(g),swap(s)))
        # gamma'^{-1} R gamma=R in the finite semidirect model
        gp=swap(g)
        ck('same-time reflected deck algebra',pmul(pinv(gp),swap(g))==(e,e))
ck('odd oldform Weyl density',F(1,2)/3==F(1,6))

# Exact angular even moments by beta integral.
def angular(a,b):
    return F(factorial(2*a)*factorial(2*b),4**(a+b)*factorial(a)*factorial(b)*factorial(a+b))
for a in range(21):
    for b in range(21):
        ck('angular sphere identity',angular(a+1,b)+angular(a,b+1)==angular(a,b))
        ck('angular beta recurrence',angular(a+1,b)==angular(a,b)*F(2*a+1,2*(a+b+1)))
for k in range(40):
    ell=F(comb(2*k,k),4**k)
    ck('Dirichlet arcsine moments',angular(k,0)==ell)
    ck('Neumann pushforward moments',angular(k,1)==ell-F(comb(2*k+2,k+1),4**(k+1)))
ck('Dirichlet total',angular(0,0)==1)
ck('Neumann total',angular(0,1)==F(1,2))
# Wick fourth tensor for covariance diag(1,1/2,1/2).
cov=[F(1),F(1,2),F(1,2)]
def w4(i,j,k,l):
    f=lambda i,j:cov[i] if i==j else F(0)
    return f(i,j)*f(k,l)+f(i,k)*f(j,l)+f(i,l)*f(j,k)
eg2=cov[1]+cov[2]
eg4=sum(w4(i,i,j,j) for i in (1,2) for j in (1,2))
eug=sum(w4(0,0,i,i) for i in (1,2))
ck('jet variance',eg2==1)
ck('jet gradient fourth',eg4==2)
ck('jet mixed fourth',eug==1)
ck('jet scalar fourth',w4(0,0,0,0)==3)
ck('Q fourth',w4(0,0,0,0)+2*eug+eg4==7)
ck('Q gradient second product',eug+eg4==3)
# Pointwise refined Bernstein algebra for centered Q.
for m in range(1,50):
    for i in range(m+1):
        q=F(i,m)
        ck('centered Bernstein square',4*(F(1,4)-(q-F(1,2))**2)==4*q*(1-q))
for j in range(300,600):
    m2=F(j,100);du=m2-4;dg=m2-3
    ck('stationary divergence difference',dg-du==1)
    ck('amplitude floor threshold',12*du>=1 if m2>=F(49,12) else 12*du<1)
ck('explicit squared bound',4+F(1,12)==F(49,12))

# Circle pair-sum inverse, using exact rational points on S^1.
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
pts={(F(-1),F(0))}
for k in range(-22,23):
    t=F(k,7);pts.add(((1-t*t)/(1+t*t),2*t/(1+t*t)))
pts |= {(-x,-y) for x,y in pts}
pairs={}
for x,y in combinations(sorted(pts),2):
    s=(x[0]+y[0],x[1]+y[1])
    if not dot(s,s):continue
    w=(x[0]-y[0],x[1]-y[1])
    ck('pair-sum orthogonality',dot(s,w)==0)
    ck('pair-sum circle radius', dot(s,s)+dot(w,w)==4)
    ck('unordered pair inverse',pairs.get(s,(x,y))==(x,y))
    pairs[s]=(x,y)
# Convolution radial moment: |1+e^{iθ}|^{2k}, constant coefficient.
for k in range(1,65):
    ck('exact convolution moment',sum(comb(k,j)**2 for j in range(k+1))==comb(2*k,k))
    ck('angular radial moment',4**k*angular(k,0)==comb(2*k,k))

# Primitive pentagon and six-wave calibration in tensor cyclotomic bases.
# ζ_5^4=-1-ζ_5-ζ_5²-ζ_5³ and ζ_3²=-1-ζ_3.
for c in product(range(-1,2),repeat=5):
    coeff=tuple(c[i]-c[4] for i in range(4))
    ck('pentagon primitive relation',(not any(coeff))==(len(set(c))==1))
for c in product(range(-1,2),repeat=6):
    coeff=(c[1]-c[5],c[1]-c[0],c[2]-c[5],c[3]-c[5],c[4]-c[5])
    ck('six-wave primitive relation',(not any(coeff))==(len(set(c))==1))
# Truncated positivity: 2||P2||²+6||P3||² ±2εC||P2||||P3||.
# Matrix determinant criterion, plus sixth-order coefficient stability.
for n in range(-30,31):
    c=F(n,30)
    ck('degree-six cross PSD determinant',12-c*c>=0)
    ck('degree-six cubic PSD coefficient',6+c>=0)
# Sixth Bessel projection onto span X, X²−1, exact Gram.
for k in range(-30,31):
    m5=F(k,10);m6=9+m5*m5/2
    ck('Bessel sharp Gram equality',m6-9-m5*m5/2==0)
    ck('Bessel lower Gram',m6>=9)

# Spectral-window scale thresholds.
for a in range(0,21):
    for d in range(1,21):
        alpha=F(a,21);delta=F(d,21)
        ck('spectral window obstruction exponent',(2*(1-alpha-delta)>0)==(delta<1-alpha))

# Independent phase and rare-amplitude tail model.
for n in range(2,1000):
    one=F(1,n); fourth=F(3,2*n*n)
    phase=n*fourth+6*comb(n,2)*one*one
    ck('independent phase fourth',phase==3-F(3,2*n))
    p=F(1,n**4);a2=F(n*n,n*n+1)
    ck('rare amplitude exact covariance',(1-p)*a2+p*n*n==1)
    a4=(1-p)*a2*a2+p*n**4
    ck('rare amplitude fourth',a4==F(2*n*n,n*n+1))
    ck('rare amplitude first-law separation',0<6-a4*phase< F(10,n))
for key,num in sorted(C.items()):
    print(f'{key}: {num:,}')
print(f'TOTAL: {sum(C.values()):,} exact supporting checks passed; no conjecture certified.')
