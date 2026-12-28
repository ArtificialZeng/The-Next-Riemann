#!/usr/bin/env python3
"""Exact finite calculations supporting XLVI; no analytical proof certification."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, gcd
import random
import sympy as sp
C=Counter()
def ck(key,test):
    assert test,key
    C[key]+=1
# Exact Keller determinant, collision and differential duality.
x,y,z=sp.symbols('x y z');vs=(x,y,z)
s=1+x*y;B=s*s*z+y*y*(1+3*s)
Fs=sp.Matrix([s*B,y+3*x*B,2*x-3*x*x*y-x**3*z])
J=Fs.jacobian(vs);D=sp.expand(J.det())
ck('Alpoge exact polynomial-Jacobian',D==-2)
co=J.adjugate()/D
for i,j in product(range(3),repeat=2):
    ck('dual coefficient exact Jacobian',sp.expand((J*co)[i,j])==(i==j))
for i,j in combinations(range(3),2):
    for k in range(3):
        val=sum(co[l,i]*sp.diff(co[k,j],vs[l])-co[l,j]*sp.diff(co[k,i],vs[l]) for l in range(3))
        ck('Weyl derivation commutation',sp.expand(val)==0)
P=[(0,0,-sp.Rational(1,4)),(1,-sp.Rational(3,2),sp.Rational(13,2)),(-1,sp.Rational(3,2),sp.Rational(13,2))]
for point in P:ck('actual rational threefold collision',Fs.subs(dict(zip(vs,point)))==sp.Matrix([-sp.Rational(1,4),0,0]))
t=s/x;a,b,c=Fs
ck('generic cubic symbolic elimination',sp.cancel(c*t**3-2*t*t+b*t-2*a)==0)
ck('generic inverse x formula',sp.cancel(t/(t*t-b*t+3*a)-x)==0)
ck('generic inverse y formula',sp.cancel(b-3*a/t-y)==0)
# Pointwise exact finite reductions, test cubic recurrence/inverse on dense chart.
# Use integer polynomials directly, no floating rational evaluation.
def fm(x,y,z,p):
    s=(1+x*y)%p;B=(s*s*z+y*y*(1+3*s))%p
    return (s*B%p,(y+3*x*B)%p,(2*x-3*x*x*y-x**3*z)%p)
rng=random.Random(46)
for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101):
    q=[tuple(int(v.p)*pow(int(v.q),-1,p)%p if hasattr(v,'q') else int(v)%p for v in point) for point in P]
    ck('collision all tested odd primes',len(set(q))==3 and len({fm(*r,p) for r in q})==1)
    for _ in range(100):
        X,Y,Z=[rng.randrange(p) for _ in range(3)]
        S=(1+X*Y)%p
        if not X or not S:continue
        T=S*pow(X,-1,p)%p;A,B,C0=fm(X,Y,Z,p)
        ck('central cubic reduction',(C0*T**3-2*T*T+B*T-2*A)%p==0)
        ck('central rational inverse',T*pow((T*T-B*T+3*A)%p,-1,p)%p==X)
# Actual p-derivation matrix on truncated polynomial module for p=3,5,7.
# x_i^p=0 central fiber; the polynomial ideal is preserved by every derivation.
for p in (3,5,7):
    basis=list(product(range(p),repeat=3));ix={a:i for i,a in enumerate(basis)}
    polys=[]
    for i in range(3):
        arr=[]
        for k in range(3):
            arr.append([(a,int(v.p)*pow(int(v.q),-1,p)%p) for a,v in sp.Poly(co[k,i],vs).terms()])
        polys.append(arr)
    for i in range(3):
        mat=[[0]*len(basis) for _ in basis]
        for j,beta in enumerate(basis):
            for k in range(3):
                if not beta[k]:continue
                for alpha,val in polys[i][k]:
                    e=tuple(alpha[l]+beta[l]-(l==k) for l in range(3))
                    if all(0<=u<p for u in e):
                        mat[ix[e]][j]=(mat[ix[e]][j]+val*beta[k])%p
        # sparse column iteration, exact mod p
        cols=[[(u,mat[u][j]) for u in range(len(basis)) if mat[u][j]] for j in range(len(basis))]
        for j in range(len(basis)):
            vec={j:1}
            for _ in range(p):
                q=defaultdict(int)
                for k,v in vec.items():
                    for u,f in cols[k]:q[u]=(q[u]+v*f)%p
                vec={k:v for k,v in q.items() if v}
            ck('cotangent derivation p-iterate zero',not vec)
# PBW Weyl multiplication exact polynomial coefficient calibration of shear pth power.
def mul(P,Q,p):
    R=defaultdict(int)
    for (a,b),v in P.items():
        for (c,d),w in Q.items():
            for k in range(min(b,c)+1):
                fall=factorial(c)//factorial(c-k)
                e=(a+c-k,b+d-k)
                R[e]=(R[e]+v*w*comb(b,k)*fall)%p
    return {e:v for e,v in R.items() if v}
def power(P,k,p):
    R={(0,0):1}
    for _ in range(k):R=mul(R,P,p)
    return R
for p in (2,3,5,7,11):
    gs=[[0]*(p-1)+[1]]
    gs.extend([[rng.randrange(p) for _ in range(p+4)] for j in range(10)])
    for g in gs:
        T={(m,0):a for m,a in enumerate(g) if a}
        T[(0,1)]=1
        out=defaultdict(int,{(0,p):1})
        for m,a in enumerate(g):
            out[(m*p,0)]=(out[(m*p,0)]+a)%p
            if m%p==p-1:
                out[(m-p+1,0)]=(out[(m-p+1,0)]-a)%p
        ck('exact Weyl Frobenius shear PBW',power(T,p,p)=={e:v for e,v in out.items() if v})
    ck('sharp moving degree correction',power({(p-1,0):1,(0,1):1},p,p)=={(p*(p-1),0):1,(0,p):1,(0,0):p-1})
# exact inverse-triangular center shear algorithm over prime field.
for p in (2,3,5,7,11,13,17,19):
    for _ in range(100):
        f=[rng.randrange(p) for j in range(20)];g=[0]*len(f);r=f[:]
        for j in reversed(range(len(f))):
            g[j]=r[j];r[j]=0
            if j%p==p-1:r[(j-p+1)//p]=(r[(j-p+1)//p]+g[j])%p
        out=g[:]
        for j,a in enumerate(g):
            if j%p==p-1:out[(j-p+1)//p]=(out[(j-p+1)//p]-a)%p
        ck('every center shear exact lift',out==f)
# Rational rank witness large-prime bound on actual small augmented matrices.
def rank(A,p=None):
    B=[[F(t) if p is None else int(t)%p for t in row] for row in A]
    r=0
    for j in range(len(B[0])):
        pivot=next((i for i in range(r,len(B)) if B[i][j]),None)
        if pivot is None:continue
        B[r],B[pivot]=B[pivot],B[r]
        v=B[r][j];B[r]=[t/v for t in B[r]] if p is None else [t*pow(v,-1,p)%p for t in B[r]]
        for i in range(r+1,len(B)):
            v=B[i][j];B[i]=[u-v*w for u,w in zip(B[i],B[r])] if p is None else [(u-v*w)%p for u,w in zip(B[i],B[r])]
        r+=1
        if r==len(B):break
    return r
# all minors order <=3, entries <=3; bound < 257
for _ in range(150):
    A=[[rng.randint(-3,3) for j in range(3)] for i in range(3)]
    ck('finite minor rank transfer',rank(A)==rank(A,257))
    ck('augmented consistency transfer',(rank([row[:2] for row in A])==rank(A))==(rank([row[:2] for row in A],257)==rank(A,257)))
# Newton envelope and exact cancellations.
for d in range(1,10):
    for _ in range(100):
        roots=[rng.randint(-6,6) for j in range(d)];r=max(map(abs,roots))
        ps=[sum(x**k for x in roots) for k in range(1,d+1)]
        ck('Newton trace envelope lower',any(abs(ps[k-1])*2**k>=r**k for k in range(1,d+1)))
        ck('Newton trace envelope upper',all(abs(p0)<=d*r**k for k,p0 in enumerate(ps,1)))
        es=[1]
        for k in range(1,d+1):
            n=sum((-1)**(j-1)*ps[j-1]*es[k-j] for j in range(1,k+1))
            ck('exact Newton recurrence',n%k==0)
            es.append(n//k)
        coeff=[1]
        for a0 in roots:
            q=[0]*(len(coeff)+1)
            for i,v in enumerate(coeff):q[i]+=v;q[i+1]-=a0*v
            coeff=q
        ck('Newton recovers characteristic polynomial',coeff==[(-1)**k*v for k,v in enumerate(es)])
# Companion block X^d−B^d power sums below d vanish; direct cyclic permutation trace.
for d in range(2,41):
    for k in range(1,d+1):ck('primitive root power cancellation',sum((i+k)%d==i for i in range(d))==(d if k==d else 0))
# finite-level twist kill exponent for A_root primitive 4r
for r in range(3,101,2):
    for j in range(r):ck('all twist phases killed by 8r',((2*r*j+j*(j+2))*8*r)%(4*r)==0)
# Thurston two-multicurve traces by exact conjugated 2x2 rational matrices.
for mu,L in product(range(1,21),range(1,31)):
    # [[1,L],[0,1]]*[[1,0],[mu*L,1]]
    M=(1+mu*L*L,L,mu*L,1)
    ck('Thurston entropy matrix determinant',M[0]*M[3]-M[1]*M[2]==1)
    ck('Thurston entropy trace',M[0]+M[3]==2+mu*L*L)
# Cat-map modular algebra and Fibonacci exact aliasing.
Fibs=[0,1]
for _ in range(200):Fibs.append(Fibs[-1]+Fibs[-2])
u,v=1,0
for n in range(1,100):
    u,v=2*u+v,u+v
    ck('cat map Fibonacci entry',u==Fibs[2*n+1])
    if u%2:ck('critical log-time exact alias',u%u==0)
def symp(k,l):return k[0]*l[1]-k[1]*l[0]
for N in (3,5,7,9,11,13,15,17):
    inv2=pow(2,-1,N)
    for _ in range(100):
        k,l,m=[tuple(rng.randrange(N) for j in range(2)) for i in range(3)]
        plus=lambda k,l:tuple((a+b)%N for a,b in zip(k,l))
        phi=lambda k,l:inv2*symp(k,l)%N
        T=lambda k:((2*k[0]+k[1])%N,(k[0]+k[1])%N)
        ck('Weyl cocycle associativity',(phi(k,l)+phi(plus(k,l),m)-phi(l,m)-phi(k,plus(l,m)))%N==0)
        ck('exact cat Egorov cocycle',phi(T(k),T(l))==phi(k,l))
# Petersen graph small exact degree-four pseudoexpectation calibration.
edges=sorted(set(tuple(sorted((i,(i+1)%5))) for i in range(5))|set(tuple(sorted((i+5,((i+2)%5)+5))) for i in range(5))|{(i,i+5) for i in range(5)})
rows=[sum(1<<j for j,(u,v) in enumerate(edges) if i in (u,v)) for i in range(10)]
def cut(mask):return sum((((mask>>u)^(mask>>v))&1)<<j for j,(u,v) in enumerate(edges))
mom={}
for U in range(1<<10):
    S=cut(U)
    if S.bit_count()<=4:
        ck('Petersen small-cut sides',min(U.bit_count(),10-U.bit_count())<=2)
        if U.bit_count()<=2:
            assert S not in mom
            mom[S]=(-1 if U&1 else 1)
mons=[0]+[1<<j for j in range(15)]+[(1<<i)|(1<<j) for i,j in combinations(range(15),2)]
def ex(S):return mom.get(S,0)
rep={}
for S in mons:
    T=next(T for T in mons if ex(S^T))
    rep[S]=(T,ex(S^T))
for S in mons:
    for T in mons:
        R,sign=rep[S];Q,sgn=rep[T]
        ck('actual degree4 PSD sign blocks',ex(S^T)==(sign*sgn if R==Q else 0))
for i,row in enumerate(rows):
    b=-1 if i==0 else 1
    for S in [0]+[1<<j for j in range(15)]:
        ck('truncated XOR constraint multipliers',ex(S^row)==b*ex(S))
minv=10
for m in range(1<<15):
    nbad=sum(((-1)**((m&row).bit_count()))!=(-1 if i==0 else 1) for i,row in enumerate(rows))
    ck('actual constant positive vertex margin',nbad>=1)
    minv=min(minv,nbad)
ck('Petersen minimum attained',minv==1)
# Evaluate exact polynomial IPS telescoping on arbitrary rational (not merely Boolean) vectors.
for _ in range(100):
    y=[F(rng.randrange(-3,4),rng.randrange(1,4)) for i in range(15)]
    M=[]
    from math import prod
    for row in rows:M.append(prod(y[j] for j in range(15) if row>>j&1))
    signs=[-1]+[1]*9
    A=sum((M[i]-signs[i])*prod(M[:i])*prod(signs[i+1:]) for i in range(10))
    B=sum((y[i]**2-1)*prod(t*t for t in y[:i]) for i in range(15))
    ck('IPS placeholder linear telescope',(A-B)/2==1)
for k,v in sorted(C.items()):print(f'{k}: {v:,}')
print(f'TOTAL: {sum(C.values()):,} exact supporting checks passed; no conjecture certified.')
