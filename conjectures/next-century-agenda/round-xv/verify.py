#!/usr/bin/env python3
"""Exact finite calibrations of Round XV. No infinite conjecture proved here."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

checks=0
def check(x):
    global checks
    assert x
    checks+=1
def primes_to(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(n+1) if a[p]]
prime_list=primes_to(400000)
@lru_cache(maxsize=None)
def factors(n):
    a=[]
    for p in prime_list:
        if p*p>n:break
        if n%p==0:
            a.append(p)
            while n%p==0:n//=p
    if n>1:a.append(n)
    return tuple(a)

# Exact deterministic conditional expectation for subexponential-height construction.
start=checks
def crt(residues):
    x,M=0,1
    for p,a in residues:
        assert gcd(M,p)==1
        x+=M*((a-x)*pow(M,-1,p)%p);M*=p
    return x,M
for X in (200,500,1000,3000):
    for d in (2,3,4,6):
        ns=list(range(X,2*X));y=isqrt(X)
        ps=[p for p in prime_list if 2*d+3<=p<=y]
        # Probability of remaining noncoverage per n; exact rational weights.
        future={n:prod((F(1)-F(gcd(d,p-1),p-1)) if n%p else F(1) for p in ps) for n in ns}
        expected=sum(future.values(),F(0));uncovered=set(ns);assigned={}
        residues=[(4,2)]+[(p,0) for p in prime_list if 3<=p<2*d+3]
        for p in ps:
            u=F(gcd(d,p-1),p-1)
            for n in uncovered:
                if n%p:future[n]/=1-u
            groups={}
            for n in uncovered:
                if n%p:
                    h=pow(n,d,p)
                    if h not in groups:groups[h]=[F(0),[]]
                    groups[h][0]+=future[n];groups[h][1].append(n)
            if groups:
                h,(_,chosen)=max(groups.items(),key=lambda q:(q[1][0],-q[0]))
            else:h,chosen=1,[]
            residues.append((p,-h%p))
            for n in chosen:
                assigned[n]=p;uncovered.remove(n)
        check(len(uncovered)<=expected)
        fresh=iter(p for p in prime_list if p>2*X)
        for n in sorted(uncovered):
            p=next(fresh);residues.append((p,-pow(n,d,p)%p));assigned[n]=p
        c0,M=crt(residues)
        while M<(2*X)**d:
            p=next(fresh);q,MM=crt(residues+[(p,0)]);residues.append((p,0));c0,M=q,MM
        # For each tested n test absence of prime powers using its designated prime,
        # no factoring of the huge integer C+n^d.
        def good(C):
            for n,p in assigned.items():
                z=C+n**d
                if z%p:return False
                while z%p==0:z//=p
                if z==1:return False
            return True
        j=next(j for j in range(1,X*X+1) if good(c0+j*M))
        C=c0+j*M
        check(C>=M and C%4==2)
        check(all(C%p==a%p for p,a in residues))
        check(len(assigned)==X)
        for n,p in assigned.items():
            z=C+n**d;check(z%p==0)
            while z%p==0:z//=p
            check(z>1)
        # Admissibility: small primes have C=0, larger p>d have <=d roots.
        check(all(C%p==0 for p in prime_list if p<2*d+3))
        print(f"cover X={X} d={d}: uncovered-before-CRT={len(uncovered)}, modulus bits={M.bit_length()}, translate={j}")
print("Exact moving-constant CRT counterexamples:",checks-start)

# Positive Markov truncation, root intersections and residue counts.
start=checks
polys=[lambda n:n*n+1,lambda n:n**3+3]
for X in (30,48,64,100):
    u=(F(1,256),F(2,256));Y=isqrt(X)
    sums=F(0)
    for n in range(X,2*X):
        labels=[(p,i) for i,P in enumerate(polys) for p in factors(P(n))]
        T=F(0)
        for mask in range(1<<len(labels)):
            selected=[v for j,v in enumerate(labels) if mask>>j&1]
            if prod({p for p,i in selected})<=Y:T+=prod(u[i] for p,i in selected)
        full=prod((1+u[i])**len(factors(P(n))) for i,P in enumerate(polys))
        check(full/2<=T<=full);sums+=T
    w={}
    for p in prime_list:
        if p>Y:break
        w[p]=sum(prod(u[i] for i in S)*sum(all(polys[i](a)%p==0 for i in S) for a in range(p))
                 for j in (1,2) for S in combinations(range(2),j))
    main=F(0)
    for d in range(1,Y+1):
        fs=factors(d)
        if prod(fs)==d:main+=prod(w[p] for p in fs)/d
    check(abs(sums/X-main)<=F(Y,X)*main)
print("Exact positive-divisor/Chebyshev truncation identities:",checks-start)

# Actual finite integer-polynomial corner counts and disk certificates.
start=checks
def pol_counts(P,X):
    c=Counter()
    pcount=0;pp=0
    for n in range(X,2*X):
        vals=[f(n) for f in P];fs=[factors(v) for v in vals]
        c[tuple(len(q)-1 for q in fs)]+=1
        if all(len(q)==1 and q[0]==v for v,q in zip(vals,fs)):pcount+=1
        pp+=sum(len(q)==1 and q[0]!=v for v,q in zip(vals,fs))
    return c,pcount,pp
def diagonal_cert(c,g):
    c1=Counter()
    for a,v in c.items():c1[sum(a)]+=v
    degree=max(c1)
    def ev(a):return sum(v*a**e*g**(degree-e) for e,v in c1.items())
    return sum(ev(a+1)<2*ev(a) for a in range(g+1))
def cube_cert(c,g):
    k=len(next(iter(c)));degs=[max(a[i] for a in c) for i in range(k)]
    pre=[[[a**e*g**(d-e) for e in range(d+1)] for a in range(g+2)] for d in degs]
    def ev(x):return sum(v*prod(pre[i][x[i]][a[i]] for i in range(k)) for a,v in c.items())
    return sum(ev(tuple(a+1 for a in x))<2*ev(x) for x in product(range(g+1),repeat=k)),(g+1)**k
diag_ok=diag_total=diag_disks=cube_ok=cube_total=cube_disks=0
for X in (100,300,1000):
    families=[
      ("n2+1",[lambda n:n*n+1]),
      ("n3+3",[lambda n:n**3+3]),
      ("pair",[lambda n:n*n+1,lambda n:n*n+7]),
      ("triple",[lambda n:n*n+1,lambda n:n*n+7,lambda n:n**3+3]),
      ("moving-constant",[lambda n:n*n+2*X*X+1]),
      ("moving-leading",[lambda n:X*n*n+X+1])]
    # quartic fixed family with bounded trial-division range
    if X<=300:families.append(("n4+1",[lambda n:n**4+1]))
    for name,P in families:
        c,pc,pp=pol_counts(P,X);k=len(P)
        n0=c[(0,)*k];check(sum(c.values())==X);check(0<=n0-pc<=pp)
        for p in (2,3,5,7,11,13,17):check(any(all(f(a)%p for f in P) for a in range(p)))
        g=200;d=diagonal_cert(c,g);diag_total+=1;diag_disks+=d
        if d==g+1:diag_ok+=1
        line=f"integer {name} X={X}: corner={n0}, primes={pc}, diagonal {d}/{g+1}"
        if k>=2:
            g=20;b,total=cube_cert(c,g);cube_total+=1;cube_disks+=b
            if b==total:cube_ok+=1
            line+=f", cube {b}/{total}"
        print(line)
print("Exact integer polynomial coefficients/prime-power checks:",checks-start)
print("Fully certified diagonal radius 1/400:",diag_ok,"/",diag_total,"disks passed:",diag_disks)
print("Fully certified pair/triple cube radius 1/40:",cube_ok,"/",cube_total,"disks passed:",cube_disks)

# Prime finite-field models: exact quadratic cycle type, joint character sum.
start=checks
def chi(x,q):
    x%=q
    if x==0:return 0
    return 1 if pow(x,(q-1)//2,q)==1 else -1
for q in [p for p in prime_list if 5<=p<=97]:
    sym=Counter(chi(4*a+1,q) for a in range(q))
    check(sym==Counter({1:(q-1)//2,-1:(q-1)//2,0:1}))
    for c in (2,3,q-1):
        if c%q in (0,1):continue
        check(sum(chi((4*a+1)*(4*c*a+c*c),q) for a in range(q))==-chi(c,q))
        counts=Counter((chi(4*a+1,q)==1,chi(4*c*a+c*c,q)==1) for a in range(q))
        check(sum(counts.values())==q)
        for s in product((False,True),repeat=2):
            check(abs(4*counts[s]-q)<=8)
print("Exact finite-field quadratic/character identities:",checks-start)

# Finite factorization degrees for nonsquare constant comparison,
# using small-prime polynomial division without external dependencies.
start=checks
def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0:a.pop()
    return a
def remdiv(a,b,p):
    a=list(a);out=[0]*max(1,(len(a)-len(b)+1))
    for j in range(len(a)-len(b),-1,-1):
        c=a[j+len(b)-1]*pow(b[-1],-1,p)%p;out[j]=c
        for k in range(len(b)):a[j+k]=(a[j+k]-c*b[k])%p
    return trim(out),trim(a)
def irreducibles(q,m):
    ls=[]
    for d in range(1,m+1):
        for a in product(range(q),repeat=d):
            f=list(a)+[1]
            if all(remdiv(f,b,q)[1]!=[0] for b in ls if len(b)-1<=d//2):ls.append(f)
    return ls
def squareplus(a,c,q):
    h=[0]*(2*len(a)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(a):h[i+j]=(h[i+j]+x*y)%q
    h[0]=(h[0]+c)%q
    return h
for q,m in ((3,2),(5,2),(7,2),(11,2),(3,3),(5,3),(7,3)):
    c=next(c for c in range(1,q) if chi(-c,q)==-1)
    ls=irreducibles(q,m)
    for a in product(range(q),repeat=m):
        P=squareplus(list(a)+[1],c,q);pattern=[]
        for b in ls:
            while len(P)>=len(b):
                quot,rem=remdiv(P,b,q)
                if rem!=[0]:break
                pattern.append(len(b)-1);P=quot
        if len(P)>1:pattern.append(len(P)-1)
        check(sum(pattern)==2*m and all(d%2==0 for d in pattern))
print("Exact nonsquare-constant even factor degrees:",checks-start)

# Quantum graph overlaps equal kernel weight enumerators, including full marginal test.
start=checks
for L in range(3,11):
    E=[(i,(i+1)%L) for i in range(L)]
    c=Counter(sum((((x>>u)^(x>>v))&1)<<i for i,(u,v) in enumerate(E)) for x in range(1<<L))
    check(len(c)==2**(L-1) and set(c.values())=={2})
    for mask in range(1<<L):
        val=sum((-1)**((mask&y).bit_count())*v for y,v in c.items())
        check(val==((1<<L) if mask in (0,(1<<L)-1) else 0))
    for drop in range(L):
        marg=Counter()
        for y,v in c.items():marg[y&~(1<<drop)]+=v
        check(len(marg)==2**(L-1) and len(set(marg.values()))==1)
# arbitrary sparse binary B, compare sign expectation and exact kernel
for r,n,cols in ((3,4,[3,5,6,7]),(4,6,[3,5,9,6,10,12]),(4,5,[7,11,13,14,15])):
    for f in range(1<<n):
        Bf=0
        for i,c in enumerate(cols):
            if f>>i&1:Bf^=c
        expect=sum((-1)**((x&Bf).bit_count()) for x in range(1<<r))
        check(expect==(1<<r if Bf==0 else 0))
# Exact flat computational probability after Hadamard on complement of information set.
# For each generator matrix in systematic form, the unnormalized amplitude is +/-1.
for r,s in ((1,2),(2,2),(2,3),(3,2)):
    for mat in product(range(1<<r),repeat=s):
        code=[(u,sum(((u&row).bit_count()%2)<<j for j,row in enumerate(mat))) for u in range(1<<r)]
        for u in range(1<<r):
            for v in range(1<<s):
                amp=sum((-1)**((b&v).bit_count()) for a,b in code if a==u)
                check(amp*amp==1)
print("Exact shallow quantum parity/marginal/flat-basis identities:",checks-start)
print("TOTAL exact assertions:",checks)
print("Finite disk counts separate; any failed sufficient disk test is not a located zero. No infinite Poly-UFZT or complexity conjecture is numerically proved.")
