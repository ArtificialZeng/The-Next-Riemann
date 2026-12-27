#!/usr/bin/env python3
"""Exact finite calibrations. No assertion about eventual uniform zero-freeness."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, factorial, isqrt, prod, gcd

checks=0
def check(x):
    global checks
    assert x
    checks+=1

def omega_sieve(N):
    w=[0]*(N+1)
    primes=[]
    for p in range(2,N+1):
        if w[p]==0:
            primes.append(p)
            for j in range(p,N+1,p):
                w[j]+=1
    return w,set(primes)

W,PRIMES=omega_sieve(200100)
# Correlated arithmetic systems: coefficient polynomial and origin correction.
def counts(forms,lo,hi):
    return Counter(tuple(W[a*n+b]-1 for a,b in forms) for n in range(lo,hi))
def diagonal(c):
    return Counter({j:sum(v for e,v in c.items() if sum(e)==j)
                    for j in set(map(sum,c))})

samples=[]
for X in (100,1000,10000,50000):
    for shifts in ((0,2),(0,2,6),(0,6,12,18)):
        forms=[(1,h) for h in shifts]
        c=counts(forms,X,2*X)
        samples.append((f"shift:{X}:{shifts}",forms,X,2*X,c))
for X in (100,1000,10000,50000,100000,200000):
    lo=(X+2)//3
    hi=2*X//3+1
    forms=[(1,0),(-1,X)]
    c=counts(forms,lo,hi)
    samples.append((f"Goldbach:{X}",forms,lo,hi,c))
for name,forms,lo,hi,c in samples:
    k=len(forms)
    check(sum(c.values())==hi-lo)
    check(all(e>=0 for exponents in c for e in exponents))
    powers=c.get((0,)*k,0)
    primes=sum(all(a*n+b in PRIMES for a,b in forms) for n in range(lo,hi))
    pp=sum(W[a*n+b]==1 and a*n+b not in PRIMES
           for n in range(lo,hi) for a,b in forms)
    check(0<=powers-primes<=pp)
    check(powers>0)
    for p in (2,3,5,7,11,13,17,19):
        check(any(all((a*r+b)%p for a,b in forms) for r in range(p)))
    if name.startswith("Goldbach") or name.startswith("shift:50000"):
        print(name, "prime-power tuples",powers,"prime tuples",primes)
print("Exact finite tuple coefficient / prime-power checks:",checks)

# Correlated local CRT partition polynomials.
start=checks
def local_poly(forms,p):
    return Counter(tuple(int((a*r+b)%p==0) for a,b in forms) for r in range(p))
def multiply(a,b):
    c=Counter()
    for x,n in a.items():
        for y,m in b.items():
            c[tuple(i+j for i,j in zip(x,y))]+=n*m
    return c
for forms in ([(1,0),(1,2)],[(1,0),(2,1)],[(1,0),(-1,100)],
              [(1,0),(1,6),(1,12),(1,18)]):
    k=len(forms)
    for ps in ((2,3,5),(2,3,5,7),(2,3,5,7,11)):
        q=prod(ps)
        c=Counter({(0,)*k:1})
        for p in ps:
            f=local_poly(forms,p)
            check(f[(0,)*k]/F(p)>=F(1,k+1))
            c=multiply(c,f)
        direct=Counter(tuple(sum((a*r+b)%p==0 for p in ps) for a,b in forms)
                       for r in range(q))
        check(c==direct)
    delta=F(1,8*k*(k+1))
    check(k*delta*(1+delta)**(k-1)<F(1,2*(k+1)))
check(local_poly([(1,0),(1,2)],2)==Counter({(0,0):1,(1,1):1}))
check(local_poly([(1,0),(1,2)],3)==Counter({(0,0):1,(1,0):1,(0,1):1}))
print("Exact correlated CRT checks:",checks-start)

# Positive subset truncation and affine CRT error; rational arithmetic only.
start=checks
def prime_divisors(n):
    fs=[]
    p=2
    while p*p<=n:
        if n%p==0:
            fs.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:fs.append(n)
    return fs
def trunc_n(forms,n,u,Y):
    labels=[(p,i) for i,(a,b) in enumerate(forms) for p in prime_divisors(a*n+b)]
    ans=F(0)
    for mask in range(1<<len(labels)):
        selected=[labels[j] for j in range(len(labels)) if mask>>j&1]
        D=prod({p for p,_ in selected})
        if D<=Y:
            ans+=prod(u[i] for _,i in selected)
    full=prod((1+u[i])**W[a*n+b] for i,(a,b) in enumerate(forms))
    return ans,full
for X in (64,100,144,225):
    for forms in ([(1,0),(1,2)],[(1,0),(2,1)],[(1,0),(-1,3*X)]):
        k=len(forms); Y=isqrt(X); u=[F(i+1,32*k*k) for i in range(k)]
        lo=X;hi=2*X;M=hi-lo
        Wp={}
        for p in PRIMES:
            if p>Y:continue
            s=F(0)
            for q in range(1,k+1):
                for inds in combinations(range(k),q):
                    if any(all((forms[i][0]*r+forms[i][1])%p==0 for i in inds)
                           for r in range(p)):
                        s+=prod(u[i] for i in inds)
            Wp[p]=s
            check(0<=s<1)
        main=F(0); err=F(0)
        for d in range(1,Y+1):
            fs=prime_divisors(d)
            if prod(fs)==d:
                wd=prod(Wp[p] for p in fs)
                main+=F(wd,d)
                err+=F(wd,M)
        T=F(0)
        for n in range(lo,hi):
            a,b=trunc_n(forms,n,u,Y)
            check(a<=b<=2*a)
            T+=a/M
        check(abs(T-main)<=err)
print("Exact positive divisor truncation checks:",checks-start)

# Monic-polynomial cycle law: count by degree and number of distinct irreducibles.
start=checks
def mobius(n):
    ps=prime_divisors(n) if n>1 else []
    return (-1)**len(ps) if prod(ps)==n else 0
def irr(q,j):
    a=sum(mobius(e)*q**(j//e) for e in range(1,j+1) if j%e==0)
    check(a%j==0)
    return a//j
def factor_count(q,d):
    cnt={(0,0):1}
    for j in range(1,d+1):
        I=irr(q,j)
        # Select l distinct degree-j irreducibles and positive multiplicities totalling m.
        f={(0,0):1}
        for m in range(1,d//j+1):
            for l in range(1,min(m,I)+1):
                f[(j*m,l)]=comb(I,l)*comb(m-1,l-1)
        nxt=defaultdict(int)
        for (a,b),v in cnt.items():
            for (i,jj),r in f.items():
                if a+i<=d:nxt[(a+i,b+jj)]+=v*r
        cnt=nxt
    return Counter({l:v for (a,l),v in cnt.items() if a==d})
def cycles_poly(d):
    c={0:1}
    for j in range(d):
        z=defaultdict(int)
        for k,n in c.items():
            z[k+1]+=n
            z[k]+=j*n
        c=z
    return {k:v for k,v in c.items() if v}
for d in range(2,9):
    cycle=cycles_poly(d)
    check(sum(cycle.values())==factorial(d))
    # Enumeration verifies insertion-cycle polynomial for d<=7.
    if d<=7:
        ca=Counter()
        for perm in permutations(range(d)):
            seen=set(); k=0
            for j in range(d):
                if j not in seen:
                    k+=1;t=j
                    while t not in seen:
                        seen.add(t);t=perm[t]
            ca[k]+=1
        check(dict(ca)==cycle)
    for q in (2,3,5,7,31,101):
        c=factor_count(q,d)
        check(sum(c.values())==q**d)
        check(all(0<j<=d for j in c))
    # Exact convergence calibration for q=1009 and fixed d.
    q=1009
    c=factor_count(q,d)
    tv=sum(abs(F(c.get(j,0),q**d)-F(cycle.get(j,0),factorial(d))) for j in range(1,d+1))/2
    check(tv<F(1,50))
    if d in (2,4,8):
        print("Finite-field q=1009, d=",d,"exact TV below 1/50:",float(tv))
print("Exact finite-field / permutation checks:",checks-start)

# Finite rational certificates of diagonal complex zero-freeness.
# If |z-x|<=r and coeffs nonnegative then |P(z)-P(x)|<=P(x+r)-P(x).
# Cover real segment by rational grids of mesh 1/100, disk radius 1/100;
# this covers a 1/200 tube (triangle inequality).
start=checks
def eval_univ(c,x):
    ans=F(0)
    for j in range(max(c),-1,-1):
        ans=ans*x+c.get(j,0)
    return ans
certified=[]
for name,_,_,_,c in samples:
    coeff=diagonal(c)
    if all(eval_univ(coeff,F(j+1,100))<2*eval_univ(coeff,F(j,100))
           for j in range(101)):
        # Recheck each exact strict inequality for the recorded certificate.
        for j in range(101):
            check(eval_univ(coeff,F(j+1,100))<2*eval_univ(coeff,F(j,100)))
        certified.append(name)
check(len(certified)>=2)
print("Finite diagonal 1/200 tube certificates:",len(certified),"of",len(samples))
print("Strict rational disk checks:",checks-start)
# Full two-variable finite certificates on a 1/400 tube for selected samples.
# Integer evaluation at a common rational denominator keeps the certificate exact.
start=checks
def eval_grid(c,j,l,den):
    deg=max(sum(e) for e in c)
    return sum(v*j**e[0]*l**e[1]*den**(deg-sum(e)) for e,v in c.items())
multi=[]
for name,forms,_,_,c in samples:
    if len(forms)!=2:continue
    den=200
    ok=True
    for j in range(den+1):
        for l in range(den+1):
            if not eval_grid(c,j+1,l+1,den)<2*eval_grid(c,j,l,den):
                ok=False
                break
        if not ok:break
    if ok:
        check(ok)
        multi.append(name)
check(len(multi)>=2)
print("Finite multivariate 1/400 tube certificates:",len(multi),"of",sum(len(forms)==2 for _,forms,_,_,_ in samples))
print("Multivariate certificates compare all 201^2 rational-center disks per passing sample.")
print("Total exact finite assertions:",checks)
print("No finite certificate or simulation proves the asymptotic UFZT statement.")
