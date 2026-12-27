#!/usr/bin/env python3
"""Exact finite checks of Round XIV identities and sufficient tube disks.
No computational claim about an infinite or eventual arithmetic conjecture.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, prod, isqrt
checks=0
def check(x):
    global checks
    assert x
    checks+=1

# Exact rational parity laws, including every proper marginal.
start=checks
for k,m in ((2,5),(3,5),(4,4),(5,3)):
    p=F(1,5); r=(1-2*p)**m; eps=F(1,2**(k+1))
    b=[comb(m,n)*p**n*(1-p)**(m-n) for n in range(m+1)]
    for sig in (F(-9,10),F(-1,2),F(1,2),F(9,10)):
        c={a:prod(b[j] for j in a)*(1+sig*(-1)**sum(a))/(1+sig*r**k)
           for a in product(range(m+1),repeat=k)}
        check(sum(c.values())==1)
        check(all(x>0 for x in c.values()))
        check(sum((-1)**sum(a)*x for a,x in c.items())==(r**k+sig)/(1+sig*r**k))
    c={a:prod(b[j] for j in a)*(1+eps*prod((-1)**j-r for j in a))
       for a in product(range(m+1),repeat=k)}
    check(sum(c.values())==1 and all(x>0 for x in c.values()))
    for i in range(k):
        marg=Counter()
        for a,v in c.items(): marg[a[:i]+a[i+1:]]+=v
        for a,v in marg.items():check(v==prod(b[j] for j in a))
    # Exact centered-parity diagonal generating function at rational points.
    for x in (F(-1,4),F(0),F(1,5),F(1),F(2)):
        A=(1-p+p*x)**m; B=(1-p-p*x)**m
        check(sum(v*x**sum(a) for a,v in c.items())==A**k+eps*(B-r*A)**k)

# Finite odd-biased exact real zero. Choose C^(1/m)=1+1/m,
# sigma=-w^{-km}. Then lambda*zero tends exactly to -1/2.
for k in (2,3,5):
    for lam in (2,3,4,8,16):
        m=lam**3;p=F(lam,m);w=1+F(1,m);sig=-w**(-k*m)
        z=(1-p)*(1-w)/(p*(1+w))
        # Verify ratio before exponentiation (exact root after raising to km).
        check((1-p-p*z)/(1-p+p*z)==w)
        check(sig*w**(k*m)==-1)
        check(z<0 and abs(z)<F(1,2*lam))
        check(lam*z==-F(m-lam,2*m+1))
print("Exact parity & marginal identities:",checks-start)

# Local prime-support factors, including high-order complete collisions.
start=checks
def local(forms,p):
    return Counter(tuple(int((a*n+b)%p==0) for a,b in forms) for n in range(p))
for k in (2,3,4,5,6):
    for H in (30,210,2310,30030,510510):
        forms=[(1,i*H) for i in range(k)]
        for p in (2,3,5,7,11,13,17,19,23,29):
            if H%p==0: expected=Counter({(0,)*k:p-1,(1,)*k:1})
            else:
                if p<=k:continue
                expected=Counter({(0,)*k:p-k})
                for i in range(k):expected[tuple(int(j==i) for j in range(k))]=1
            check(local(forms,p)==expected)
            check(F(expected[(0,)*k],p)>=F(1,k+1))
        d=F(1,8*k*(k+1))
        check(k*d*(1+d)**(k-1)<F(1,2*(k+1)))
print("Exact primorial local factors:",checks-start)

# Macroscopic global prime-support polynomials for maximal primorial shifts.
# bytearray sieve, max n for k=5 and H=510510 is under 3.1 million.
start=checks
Hs=(30,210,2310,30030,510510)
samples=[(max(H,2000),H,k) for H in Hs for k in (2,3,4,5)]
N=max(2*X+(k-1)*H for X,H,k in samples)+100
omega=bytearray(N+1);prime=bytearray(N+1)
for p in range(2,N+1):
    if omega[p]==0:
        prime[p]=1
        for v in range(p,N+1,p):omega[v]+=1
def diag(c):
    ans=Counter()
    for a,v in c.items():ans[sum(a)]+=v
    return ans
def diag_cert(c,g):
    degree=max(c);dp=[g**(degree-e) for e in range(degree+1)]
    def ev(a):return sum(v*a**e*dp[e] for e,v in c.items())
    passed=0
    for a in range(g+1):
        if ev(a+1)<2*ev(a):passed+=1
    return passed
def cube_cert(c,g):
    k=len(next(iter(c)));degrees=[max(a[i] for a in c) for i in range(k)]
    powers=[[[a**e*g**(d-e) for e in range(d+1)] for a in range(g+2)] for d in degrees]
    def ev(x):
        return sum(v*prod(powers[i][x[i]][a[i]] for i in range(k)) for a,v in c.items())
    passed=0;total=(g+1)**k
    for x in product(range(g+1),repeat=k):
        if ev(tuple(a+1 for a in x))<2*ev(x):passed+=1
    return passed,total
diagonal_pass=0;diagonal_exact=0;cube_pass=0;cube_total=0;cube_disks=0
for X,H,k in samples:
    c=Counter(tuple(omega[n+i*H]-1 for i in range(k)) for n in range(X,2*X))
    check(sum(c.values())==X);check(all(min(a)>=0 for a in c))
    n0=c[(0,)*k]
    np=sum(all(prime[n+i*H] for i in range(k)) for n in range(X,2*X))
    # Compare directly to proper-power exclusions.
    pp=sum(omega[n+i*H]==1 and not prime[n+i*H] for n in range(X,2*X) for i in range(k))
    check(0<=n0-np<=pp)
    g=200; d=diag_cert(diag(c),g);diagonal_exact+=d
    if d==g+1:diagonal_pass+=1
    print(f"global H={H:6} X={X:6} k={k}: corner={n0:5} primes={np:5}; diagonal disks {d}/{g+1}")
    # multivariate certificates for pairs/triples; grids can fail without implying zeros.
    if k in (2,3) and H in (30,2310,30030,510510):
        g=20
        d,total=cube_cert(c,g);cube_total+=1;cube_disks+=d
        if d==total:cube_pass+=1
        print(f"  cube disks mesh 1/{g}: {d}/{total}")
print("Global coefficient/prime-power checks:",checks-start)
print("Fully certified finite diagonal tubes radius 1/400:",diagonal_pass,"/",len(samples)," disks passed:",diagonal_exact)
print("Fully certified finite cube tubes radius 1/40:",cube_pass,"/",cube_total," disks passed:",cube_disks)

# Exact rational sieve weights, Mobius inversion and quadratic form.
start=checks
def mu(n):
    if omega[n]==0:return 1
    for p in range(2,isqrt(n)+1):
        if n%(p*p)==0:return 0
    return (-1)**omega[n]
def phi(n):return sum(gcd(a,n)==1 for a in range(1,n+1))
for q in (3,4,5,6,7,12,15,30,77):
    for z in (6,10,16,24):
        D=[n for n in range(1,z+1) if gcd(n,q)==1 and mu(n)]
        G=sum(F(1,phi(n)) for n in D)
        y={n:F(mu(n),phi(n))/G for n in D}
        lam={d:d*sum(mu(l//d)*y[l] for l in D if l%d==0) for d in D}
        check(lam[1]==1)
        for l in D:
            check(y[l]==sum(lam[d]/d for d in D if d%l==0))
        check(sum(lam[d]*lam[e]*F(gcd(d,e),d*e) for d in D for e in D)==1/G)
        check(all(abs(lam[d])<=F(d,phi(d)) for d in D))
        cop=sum(F(1,n) for n in range(1,z+1) if gcd(n,q)==1)
        check(F(phi(q),q)*sum(F(1,n) for n in range(1,z+1))<=cop<=G)
print("Exact sieve-weight identities:",checks-start)

# Dirichlet local factor and twisted shift-Cauchy identity (finite, exact).
start=checks
def legendre(n,q):
    n%=q
    if n==0:return 0
    return 1 if pow(n,(q-1)//2,q)==1 else -1
t=F(1,5)
for chi in (-1,0,1):
    # coefficient identity (1-w)sum f_t(p^j)w^j=1-(1+t)w.
    a=[F(1)]+[-t*chi**j for j in range(1,12)]
    for j in range(1,len(a)):
        check(a[j]-chi*a[j-1]==(-t-1)*chi if j==1 else a[j]-chi*a[j-1]==0)
for q in (3,5,7,11,13,19):
    u=lambda n:legendre(n,q)
    I=list(range(100,160))
    f=lambda n:(-t)**omega[n]
    shifts=[2*q*j for j in range(1,5)]
    # Shift averaging boundary control for periodic twist.
    A=sum(f(n)*u(n) for n in I)
    for h in shifts:check(abs(sum(f(n+h)*u(n) for n in I)-A)<=2*h)
    v=[sum(f(n+h) for h in shifts)/len(shifts) for n in I]
    second=sum(x*x for x in v)
    cross=sum(sum(f(n+h)*f(n+j) for n in I) for h in shifts for j in shifts)/len(shifts)**2
    check(second==cross)
    check(sum(u(n)*x for n,x in zip(I,v))**2<=sum(u(n)**2 for n in I)*second)
    # Correct parity relation on actual prime pairs; small primes dividing q excluded.
    for M in range(2*q*10,2*q*15,2*q):
        for n in range(q+1,M-q):
            if prime[n] and prime[M-n]:
                check(u(n)*u(M-n)==u(-1))
                if u(-1)==-1:check((u(n),u(M-n)) in ((1,-1),(-1,1)))
    # Positive convolution coefficient 1*chi, including ramified primes.
    for n in range(1,80):
        a=sum(u(d) for d in range(1,n+1) if n%d==0)
        check(a>=0)
print("Exact character/Euler/shift identities:",checks-start)
print("TOTAL exact assertions:",checks)
print("All exact assertions passed. Finite disk certificates are reported separately; neither infinite UFZT nor any L-zero result is numerically proved.")
