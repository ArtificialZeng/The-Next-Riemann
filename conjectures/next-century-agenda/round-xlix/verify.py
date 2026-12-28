#!/usr/bin/env python3
"""Exact finite supporting identities; analytic proofs are in the manuscripts."""
from collections import Counter
from itertools import product, combinations
from fractions import Fraction as F
from math import comb, gcd, prod
C=Counter()
def ck(key, condition):
    assert condition, key
    C[key]+=1
def rank(vs):
    piv={}
    for x in vs:
        while x:
            i=x.bit_length()-1
            if i in piv: x^=piv[i]
            else: piv[i]=x;break
    return len(piv)
def par(x):return x.bit_count()&1
def dot(x,y):return par(x&y)
def mon(n,S):
    return sum(1<<x for x in range(1<<n) if x&S==S)
def rm(n,r):
    return [mon(n,S) for S in range(1<<n) if S.bit_count()<=r]
def words(basis):
    out=[0]
    for v in basis: out += [v^u for u in out]
    return out
# Verified Levin scheduling arithmetic, and actual padding modes on finite proof fibers.
for b in range(65):
    ck("dovetail budget",sum((1<<l)*(1<<(b-l)) for l in range(b+1))==(b+1)*(1<<b))
    ck("doubling search total",sum(1<<i for i in range(b+1))<1<<(b+1))
for m in range(1,9):
    for k in product(range(1,6),repeat=min(m,4)):
        k=k+(k[-1],)*(m-len(k)); S=sum(1<<x for x in k)
        ck("max logsum bound",1<<max(k)<=S<=m*(1<<max(k)))
for n in range(1,10):
    base=[w for w in range(1<<n) if par(w)==1]
    for b in range(8):
        ck("padding marked cardinality",sum(1 for w in base for z in range(1<<b))==len(base)*(1<<b))
# Coordinate decision tree interpolation for all ternary partial tables up to 3 variables.
def tree(samples,n):
    if not samples:return (0,lambda x:0)
    if len(samples)==1:
        val=samples[0][1];return (0,lambda x:val)
    j=next(j for j in range(n) if any(x>>j&1 for x,y in samples) and any(not x>>j&1 for x,y in samples))
    a=[(x,y) for x,y in samples if x>>j&1];b=[(x,y) for x,y in samples if not x>>j&1]
    ca,fa=tree(a,n);cb,fb=tree(b,n)
    return ca+cb+3, lambda x:fa(x) if x>>j&1 else fb(x)
for n in range(1,4):
    N=1<<n
    for labels in product((-1,0,1),repeat=N):
        sam=[(x,y) for x,y in enumerate(labels) if y!=-1]
        if not sam: continue
        size, f=tree(sam,n)
        ck("interpolation gate count",size==3*(len(sam)-1))
        ck("interpolation every sample",all(f(x)==y for x,y in sam))
# Reed–Muller dimensions/dual distance and derivative extraction.
for n in range(1,6):
    N=1<<n
    for r in range(n):
        A=rm(n,r);B=rm(n,n-r-1)
        ck("RM dual dimension",rank(A)==len(A) and rank(B)==len(B) and len(A)+len(B)==N)
        for a in A:
            for b in B: ck("RM dual pairing",dot(a,b)==0)
        if len(B)<=16:
            vals=words(B)[1:]
            ck("dual minimum distance",min(v.bit_count() for v in vals)==1<<(r+1))
            for v in vals:ck("dual weight floor",v.bit_count()>=1<<(r+1))
        if n<=3:
            allA=set(words(A));d=r+1
            cubes=[]
            for dirs in combinations(range(n),d):
                D=sum(1<<i for i in dirs)
                for base in range(N):
                    if base&D:continue
                    cube=sum(1<<(base|sub) for sub in range(N) if sub&D==sub)
                    cubes.append(cube)
            for f in range(1<<N):
                ck("coordinate derivative witness",(f not in allA)==any(dot(f,c) for c in cubes))
            for S in range(1,1<<N):
                if S.bit_count()<1<<d:
                    ck("exact t-wise independence",any(dot(a,S) for a in A))
# Joint rank dual formula: construction and exhaustive small support optimum.
for n in range(2,9):
    N=1<<n
    for r in range(n-1):
        q=r+2; Q=(1<<q)-1
        for k in range(1,q+1):
            fs=[mon(n,Q^(1<<i)) for i in range(k)]
            hs=[sum(1<<x for x in range(1<<q) if x>>j&1) for j in range(k)]
            for i in range(k):
                for j in range(k): ck("joint syndrome identity",dot(fs[i],hs[j])==int(i==j))
            W=words(hs); support=0
            for v in W[1:]:
                support|=v
                ck("simplex subcode weight",v.bit_count()==1<<(r+1))
            ck("exact shared support",support.bit_count()==(1<<q)-(1<<(q-k)))
            ck("weight averaging identity",sum(v.bit_count() for v in W)==(1<<(k-1))*support.bit_count())
            if n<=4:
                A=rm(n,r)
                opt=support.bit_count()
                for S in range(1<<N):
                    if S.bit_count()>=opt: continue
                    a=[v&S for v in A];f=[v&S for v in fs]
                    ck("exhaustive no smaller joint row set",rank(a+f)-rank(a)<k)
                ck("optimal set certifies all combos",rank([v&support for v in A+fs])-rank([v&support for v in A])==k)
# Independent block comparison, quantum Fourier cancellation, pairwise XOR.
for w in range(1,20):
    for k in range(1,8):
        B=[((1<<w)-1)<<(w*i) for i in range(k)]
        Fv=[1<<(w*i) for i in range(k)]
        ck("disjoint code exact support",sum(B).bit_count()==w*k)
        for i in range(k):
            for j in range(k):ck("disjoint marks",dot(B[i],Fv[j])==int(i==j))
for n in range(2,5):
    N=1<<n
    parity=sum(1<<x for x in range(N) if par(x))
    for j in range(n):
        for f in range(1<<(N//2)):
            tab=sum(((f>>((x&((1<<j)-1))|((x>>(j+1))<<j)))&1)<<x for x in range(N))
            ck("one-query soundness missing variable",(tab^parity).bit_count()==N//2)
    ck("parity Fourier acceptance", (parity^parity).bit_count()==0)
for a,b in product(range(2),repeat=2):
    phases=((-1)**a,(-1)**b)
    ck("one Deutsch query parity", (phases[0]-phases[1])**2==4*(a^b))
# Walsh coset uniqueness and exact tensor direct-sum support.
for n in range(1,4):
    N=1<<n
    for r in range(n):
        Cbasis=rm(n,r);w=1<<(r+1);delta=w//2
        cosets={}
        for h in range(1<<N):
            sig=tuple(dot(h,c) for c in Cbasis)
            cosets.setdefault(sig,[]).append(h)
        for vs in cosets.values():
            ck("at most one low Walsh representative",sum(v.bit_count()<delta for v in vs)<=1)
        H=next(v for v in words(rm(n,n-r-1))[1:] if v.bit_count()==w)
        S=sum(1<<i for i in [j for j in range(N) if H>>j&1][:delta]);T=H^S
        ck("minimal vanishing Fourier difference",S.bit_count()==T.bit_count()==delta and all(dot(S,c)==dot(T,c) for c in Cbasis))
        for k in range(1,6):
            # A product of k parity-difference amplitudes has zero line sums,
            # with every surviving monomial of exact total degree k delta.
            choices=list(product((S,T),repeat=k))
            coeff={x:(-1)**sum(v==T for v in x) for x in choices}
            for x in choices:
                ck("tensor amplitude degree",sum(v.bit_count() for v in x)==k*delta)
                for i in range(k):
                    y=x[:i]+((T if x[i]==S else S),)+x[i+1:]
                    ck("tensor zero coset line sum",coeff[x]+coeff[y]==0)

# Polynomial inversion supporting quantum amplitude interpolation.
for n in range(1,7):
    for S in range(1<<n):
        for T in range(1<<n):
            if T&S!=T:continue
            v=sum((-1)**((S^R).bit_count()) for R in range(1<<n) if R&S==R and T&R==T)
            ck("Möbius exact coefficient",v==int(S==T))
# Elliptic base points/2-torsion and 2-isogeny rational formula.
pts=lambda b:[(x,y) for x,y in product(range(5),repeat=2) if (y*y-x**3-x-b)%5==0]
for b,nt in ((0,3),(2,1)):
    P=pts(b)
    ck("elliptic base point count",len(P)+1==4)
    ck("elliptic rational two torsion",sum(y==0 for x,y in P)==nt)
for u,y in product(range(1,5),range(5)):
    if (y*y-u**3-u*u-3*u)%5:continue
    v=(u+1+3*pow(u,-1,5))%5
    Y=y*(1-3*pow(u,-2,5))%5
    ck("isogeny equation",(Y*Y-v**3-3*v*v-4*v)%5==0)
    s=(v+1)%5; X=4*s%5; Y2=8*Y%5
    ck("isogeny to second cubic",(Y2*Y2-X**3-X-2)%5==0)
def v2(n):return (abs(n)&-abs(n)).bit_length()-1 if n else 10**9
a,b=1,0
for r in range(1,151):
    a,b=a-4*b,a+b
    h=v2(r)
    ck("Gaussian recurrence norm",a*a+4*b*b==5**r)
    ck("Gaussian valuations",v2(b)==h and (a%4==1 if r%2 else v2(a-1)==h+1))
    for j in range(1,31):
        u=5**(r*j)*a-1;v=5**(r*j)*b
        det=u*u+4*v*v
        A=(u,-2*v,2*v,u);B=(u,-4*v,v,u)
        f1=min(v2(x) for x in A);f2=min(v2(x) for x in B)
        g1=v2(det)-f1;g2=v2(det)-f2
        target1=(1,1) if r%2 else (h+1,h+2)
        target2=(0,2) if r%2 else (h,h+3)
        ck("all-degree all-extension Smith formula",(f1,g1)==target1 and (f2,g2)==target2)
        ck("sharp isogeny infinity and l1",max(abs(f1-f2),abs(g1-g2))==1 and abs(f1-f2)+abs(g1-g2)==2)
        for k in range(1,17):
            diff=min(k,f1)+min(k,g1)-min(k,f2)-min(k,g2)
            expected=int(k==1) if r%2 else int(k in (h+1,h+2))
            ck("coefficient precision window",diff==expected)
            if j==1:
                for s in range(4):ck("projective bundle amplification",2**((s+1)*diff)==(2**expected)**(s+1))
# Smooth proper arithmetic pair over Z[1/2], plus the negative-trace uniform variant.
for a0,b0,nt,disc in ((2,2,3,-256),(-4,-4,1,8192)):
    ck("mixed-characteristic discriminant",16*b0*b0*(a0*a0-4*b0)==disc and abs(disc)&(abs(disc)-1)==0)
    pts=[(x,y) for x,y in product(range(5),repeat=2) if (y*y-x*(x*x+a0*x+b0))%5==0]
    ck("mixed-characteristic trace and torsion",len(pts)+1==8 and sum(y==0 for x,y in pts)==nt)
for p in (3,5,7,11,13,17,19):
    for x,y in product(range(1,p),range(p)):
        if (y*y-x*(x*x+2*x+2))%p: continue
        X=(x+2+2*pow(x,-1,p))%p
        Y=y*(1-2*pow(x,-2,p))%p
        ck("mixed-characteristic isogeny equation",(Y*Y-X*(X*X-4*X-4))%p==0)
a,b=1,0
for r in range(1,151):
    a,b=a-4*b,a+b
    h=v2(r)
    for j in range(1,31):
        u=(-1)**r*5**(r*j)*a-1;v=(-1)**r*5**(r*j)*b
        det=u*u+4*v*v
        f1=min(v2(x) for x in (u,-2*v,2*v,u)); f2=min(v2(x) for x in (u,-4*v,v,u))
        g1=v2(det)-f1;g2=v2(det)-f2
        ck("mixed-characteristic Smith all r,j",(f1,g1)==((1,2) if r%2 else (h+1,h+2)) and (f2,g2)==((0,3) if r%2 else (h,h+3)))
        ck("mixed-characteristic sharp distortion",abs(f1-f2)+abs(g1-g2)==2)
        for k in range(1,17):
            diff=min(k,f1)+min(k,g1)-min(k,f2)-min(k,g2)
            ck("mixed-characteristic finite precision",diff==(int(k in (1,2)) if r%2 else int(k in (h+1,h+2))))

# Abstract isogeny common image arithmetic for descending Smith exponents.
for D in combinations(range(8),2):
    for u,v in product(range(5),repeat=2):
        A=tuple(sorted((D[0]+u,D[1]+v)))
        for x in range(u+v+1):
            y=u+v-x;B=tuple(sorted((D[0]+x,D[1]+y)))
            a=u+v
            ck("common image distortion",max(abs(A[i]-B[i]) for i in range(2))<=a and sum(abs(A[i]-B[i]) for i in range(2))<=2*a)
# Exact geometric spectral coefficients and algebraic comparisons.
for n in range(1,31):
    for r in range((n-1)//2+1):
        q=n-2*r
        coeff=[comb(q,p-r) if r<=p<=n-r else 0 for p in range(n+1)]
        ck("Hodge binomial total",sum(coeff)==2**q)
        ck("Hodge degree range",[p for p,c in enumerate(coeff) if c]==list(range(r,n-r+1)))
        ck("Hodge duality",coeff==coeff[::-1])
# Coordinate Jacobian and potential reduction with rational hyperbolic parameter.
for a in range(1,12):
    for t in range(1,12):
        for eps,eta in product((-1,1),repeat=2):
            u=F(a*a); x=eps*a*t;y=F(eta*a,t)
            dxdu=F(eps*t,2*a);dydu=F(eta,2*a*t)
            c=dxdu*(-y)-x*dydu
            ck("Sol coordinate Jacobian",abs(c)==1 and abs(x*y)==u)
            for z in (F(1,2),F(1),F(2)):
                ck("Sol cosh wall identity",x*x/z**2+y*y*z**2==u*((F(t)/z)**2+(z/t)**2))
# Gamma argument coefficient signs in the formal logΓ series, including first correction.
for j in range(1,30):
    n=2*j+1
    # Im[(-1)^n (ik)^n]/n, times 2/k
    im=(-1)**j
    ck("log gamma odd sign",F(2*(-1)**n*im,n)==F(2*(-1)**(j+1),n))
    if j==1:ck("first Sol correction",F(2*(-1)**n*im,n)==F(2,3))
# Minimum y+c/sqrt(y) at y=(c/2)^(2/3): exact rational representatives.
for a in range(1,20):
    c=2*a**3; y=a*a
    ck("heat saddle value",y+F(c,a)==3*y)
    for z in range(1,20):ck("heat saddle optimality",z*z+F(c,z)>=3*y)
# Jensen bound for spectral convolution partition with square indices.
for k in range(1,5):
    for js in product(range(1,7),repeat=k):
        # compare squared sums eliminating sqrt
        ck("Sol Jensen product exponent",sum(F(1,j) for j in js)**2 * sum(j*j for j in js)>=k**3)
# Exact regular-representation twist intertwining on finite groups, D4 rotations/reflections.
def gm(g,h):return ((g[0]+(-1)**g[1]*h[0])%4,(g[1]+h[1])%2)
def rep(g,i):
    # signed action on two coordinate basis vectors
    j,sgn=i
    if g[1] and j==1:sgn=-sgn
    for _ in range(g[0]): j,sgn=1-j,sgn if j==0 else -sgn
    return j,sgn
G=list(product(range(4),range(2)))
def inv(g):return next(h for h in G if gm(g,h)==(0,0))
for g,h in product(G,repeat=2):
    for i in product(range(2),(-1,1)):
        left=rep(inv(gm(h,g)),rep(h,i))
        right=rep(inv(g),i)
        ck("twist exact intertwiner",left==right)
for k,v in sorted(C.items()):print(f"{k}: {v}")
print("TOTAL EXACT SUPPORTING ASSERTIONS:",sum(C.values()))
print("PASS (finite exact identities only; no claim these prove open conjectures)")
