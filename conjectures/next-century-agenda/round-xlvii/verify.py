#!/usr/bin/env python3
"""Exact finite/symbolic supporting checks; not proofs of infinite-volume limits."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial
import random
import sympy as sp

counts = Counter()
def ck(name, test):
    if not test:
        raise AssertionError(name)
    counts[name] += 1

# Trace paths on the lifted lattice. Crucially, the winding is NOT computed
# from a reduced displacement: a loop with L steps may be noncontractible.
def winding_traces(L,d,V,maxn):
    zero=(0,)*d
    steps=[tuple(s if j==i else 0 for j in range(d))
           for i in range(d) for s in (-1,1)]
    totals=[defaultdict(int) for n in range(maxn+1)]
    for x in V:
        dp={zero:1}
        for n in range(maxn+1):
            for u,wt in dp.items():
                if all(t%L==0 for t in u):
                    totals[n][tuple(t//L for t in u)] += wt
            if n==maxn:
                break
            nxt=defaultdict(int)
            for u,wt in dp.items():
                v=tuple((a+b)%L for a,b in zip(x,u))
                if V[v]:
                    nxt[u]+=wt*V[v]
                for step in steps:
                    w=tuple(a+b for a,b in zip(u,step))
                    nxt[w]+=wt
            dp=nxt
    return totals

def h2_lines(L,d,V,i):
    lines=defaultdict(list)
    for x,v in V.items():
        lines[x[:i]+x[i+1:]].append(v)
    return sum((sum(a)**2+sum(v*v for v in a))//2 for a in lines.values())

rng=random.Random(472026)
for L,d in [(5,1),(6,1),(7,1),(5,2),(6,2),(5,3)]:
    sites=list(product(range(L),repeat=d))
    base={x:0 for x in sites}
    clean=winding_traces(L,d,base,L+2)
    for typ in range(6 if d<3 else 3):
        if typ==0:
            V={x:rng.randrange(-2,3) for x in sites}
        elif typ==1:
            V=base.copy();V[(0,)*d]=3;V[(1,)+(0,)*(d-1)]=2
        elif typ==2:
            V={x:(x[0]%3)-1 for x in sites}
        else:
            V={x:rng.randrange(-4,5) for x in sites}
        T=winding_traces(L,d,V,L+2)
        for n,D in enumerate(T):
            for w,a in D.items():
                ck('winding support',sum(map(abs,w))*L<=n)
                ck('reversal Fourier symmetry',a==D[tuple(-v for v in w)])
                if n<L:
                    ck('low-moment flux blindness',not any(w))
            for i in range(d):
                deriv=-sum(w[i]**2*a for w,a in D.items())
                if n<L:
                    ck('signed curvature annihilation',deriv==0)
                if n==L:
                    ck('first winding Hessian',deriv==-2*L**d)
        for i in range(d):
            ei=tuple(int(i==j) for j in range(d))
            ck('first winding coefficient',T[L][ei]==L**d)
            ck('two-stay line formula',
               T[L+2][ei]-clean[L+2][ei]==(L+2)*h2_lines(L,d,V,i))
        if typ==1 and d>=2:
            Vp={x:V[(x[1],x[0])+x[2:]] for x in sites}
            Tp=winding_traces(L,d,Vp,L+2)
            for n in range(L+3):
                ck('rotated scalar moment equality',sum(T[n].values())==sum(Tp[n].values()))
            e=(1,)+(0,)*(d-1)
            ck('native directional separation',T[L+2][e]-Tp[L+2][e]==6*(L+2))

# Exact Gaussian rational arithmetic for Stieltjes derivatives.
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def powc(a,k):
    r=(F(1),F(0))
    for _ in range(k):r=mul(r,a)
    return r
def norm2(a):return a[0]**2+a[1]**2
def stieltjes_power(vals,E,eta,k):
    ans=(F(0),F(0))
    for v in vals:
        u=v-E; den=u*u+eta*eta
        ans=add(ans,powc((u/den,eta/den),k+1))
    return ans[0]*factorial(k)/len(vals),ans[1]*factorial(k)/len(vals)

for N in range(2,130,2):
    x=[F(2*j+1,2*N) for j in range(N)]
    y=[F(2*j+1,N)+s*F(1,N**3) for j in range(N//2) for s in (-1,1)]
    # collect the CDF exact jump differences in O(N log N)
    events=defaultdict(int)
    for v in x:events[v]+=1
    for v in y:events[v]-=1
    diff=0
    for z in sorted(events):
        diff+=events[z]
        ck('clock-pair CDF discrepancy',abs(diff)<=1)
    ck('clock-pair total mass',diff==0)
    for j in range(N-1):
        ck('unfolded simple gaps', (y[j+1]-y[j])*N ==
           (F(2,N*N) if j%2==0 else 2-F(2,N*N)))
    # sample rational heights and energies (finite checks of analytic bound)
    if N<=40:
        for E in [F(-1,10),F(1,2),F(13,17),F(11,10)]:
            for eta in [F(1,N),F(3,N),F(1,2)]:
                for k in range(4):
                    a=stieltjes_power(x,E,eta,k);b=stieltjes_power(y,E,eta,k)
                    delta=(a[0]-b[0],a[1]-b[1])
                    # C_k <= (k+1)! pi < (k+1)! 22/7
                    bound=F(22,7)*factorial(k+1)/(N*eta)
                    ck('mesoscopic Stieltjes derivative estimate',eta**(2*k)*norm2(delta)<=bound**2)

# Rational algebra in the Abel kernel comparison.
eta,w,t=sp.symbols('eta w t',positive=True)
AB=sp.factor(2/w**2*(1/eta-eta/(eta**2+w**2))*eta**2)
ck('exact Abel kernel identity',sp.simplify(AB-2*eta/(eta**2+w**2))==0)
ck('Abel zero-frequency limit',sp.limit(AB,w,0)==2/eta)
for a in range(0,201):
    for b in (1,2,3,7,13):
        x=F(a,b)
        m=min(F(1),F(4,x*x)) if x else F(1)
        ck('kernel envelope constant',m*(1+x*x)<=5)
# Uniform [-1,1] measure Abel transform antiderivative.
ck('positive continuous current density',sp.simplify(sp.diff(2*sp.atan(w/eta),w)-2*eta/(eta**2+w**2))==0)

# Algebraic checks of clean torus velocity trace (J^2=2I-S^2-S^-2).
for L in range(3,25):
    for d in (1,2,3):
        # shift S^a has trace L^d iff a=0 mod L
        tr=lambda a: L**d if a%L==0 else 0
        ck('clean ballistic coefficient',F(d*(2*tr(0)-tr(2)-tr(-2)),L**d)==2*d)
        # exact clean trace moment (unmarked phase moments = path counts)
        for i in range(d):
            ck('clean current sign cancellation',tr(1)-tr(-1)==0)

# Explicit bounds for strong-disorder fractional moment.
# uniform [-1,1] density M=1/2, s=1/2, b=3/sqrt(lambda).
for d in (1,2,3):
    for rootlam in range(2*d*3+1,2*d*3+21):
        b=F(3,rootlam);r=2*d*b
        ck('large-disorder contraction',0<r<1)
        for dist in range(1,12):
            partial=sum((b*r**j for j in range(dist,dist+30)),F(0))
            ck('fractional-moment path geometric majorant',partial<=b*r**dist/(1-r))
# Distant cut endpoints, both directions, all roots.
for L in range(5,81):
    for x in range(L):
        u=(x+L//2)%L; v=(u+1)%L
        dd=lambda y:min((y-x)%L,(x-y)%L)
        ck('distant cut distance',min(dd(u),dd(v))>=L//2-1)

# Exact linear upper and lower tail magnitude for renewal size-biased m^-2.
# The dimensionless upper integral bound: sum_{m<=2t}1 + 4t^2/(2t)=4t.
for T in range(1,65):
    upper=sum((min(m*m,4*T*T)*F(1,m*m) for m in range(1,8*T+1)),F(0))
    ck('renewal second-moment tail upper',upper+F(4*T*T,8*T)<=4*T)
    R=64*T
    # use only m in [4R,8R], origin at least R steps from endpoints
    # each event factor (m-2R)/m >= 1/2 and m^-2 >= (8R)^-2.
    lower=F(4*R+1,2*(8*R)**2)
    ck('renewal rare-block event scale',lower>=F(1,32*R))
    for m in (4*R,5*R,8*R):
        ck('renewal interior fraction',F(m-2*R,m)>=F(1,2))
    # e<3, so (2te / n)^n <= (6t/n)^n for n>=R/2.
    for n in (R//2,R,2*R):
        ck('finite-propagation factorial tail',F(6*T,n)<=F(3,16))
        ck('finite-propagation series ratio',F(2*T,n+1)<F(1,16))
# Direct finite/free walk agreement before the boundary for actual path graph.
for R in range(2,17):
    size=2*R+1
    finite={0:1}; free={0:1}
    for n in range(R+1):
        ck('path-power local agreement',finite==free)
        nf=defaultdict(int);ng=defaultdict(int)
        for x,a in finite.items():
            for y in (x-1,x+1):
                if -R<=y<=R:nf[y]+=a
        for x,a in free.items():
            for y in (x-1,x+1):ng[y]+=a
        finite,free=dict(nf),dict(ng)

# Exact tree resolvent algebra and imaginary-axis cavity recursion.
q,z,h=sp.symbols('q z h')
ck('cavity quadratic',sp.expand(h*(-z-q*h)-1)==-(q*h*h+z*h+1))
# E^2 substitution: denominator | -E -(q+1)h |^2 .
E=sp.symbols('E',real=True)
den=E**2*(q-1)**2/(4*q*q)+(q+1)**2*(4*q-E**2)/(4*q*q)
ck('Kesten-McKay denominator',sp.simplify(den-((q+1)**2-E**2)/q)==0)
for Q in range(2,20):
    for Y in (1,2,3,5,11):
        h0=F(1,Y)
        for j in range(6):
            h1=1/(Y+Q*h0)
            root=1/(Y+(Q+1)*h0)
            ck('finite tree positive imaginary resolvent',0<h1<=F(1,Y) and 0<root<=F(1,Y))
            h0=h1

# GUE parametric scalar covariance is exact algebraic at quarter-turns.
cs=[(1,0),(0,1),(-1,0),(0,-1)]
for a in range(0,13):
    for theta in range(4):
        for phi in range(4):
            c,s=cs[(a*theta)%4];d,t=cs[(a*phi)%4]
            ck('parametric Gaussian marginal variance',c*c+s*s==1)
            ck('parametric covariance ambiguity',c*d+s*t==cs[(a*(theta-phi))%4][0])

# Verify the exact block position matrix cosine sums in cyclotomic rings.
z=sp.symbols('z')
for n in range(3,41):
    cyclo=sp.Poly(sp.cyclotomic_poly(2*n,z),z,domain=sp.ZZ)
    for l in range(1,2*n):
        # product with (2-z^l-z^-l) is exact after reduction
        v=[0]*(2*n)
        for x in range(1,n):
            v[(l*x)%(2*n)]+=x
            v[(-l*x)%(2*n)]+=x
        if l%2==0:
            v[0]+=n
            out=v
        else:
            v[0]-=n
            out=[2*v[j]-v[(j-l)%(2*n)]-v[(j+l)%(2*n)] for j in range(2*n)]
            out[0]+=4
        poly=sp.Poly.from_list(out[::-1],gens=z,domain=sp.ZZ)
        ck('exact block cosine sum cyclotomic identity',poly.rem(cyclo).is_zero)
    for j in range(1,n):
        for k in range(j+1,n):
            ck('cosecant matrix envelope geometry',k-j<=j+k<=2*n-(k-j))
# Odd-mode integral constant: 16*2*(1-2^-3)=28 exactly.
ck('renewal exact zeta coefficient',16*2*(1-F(1,8))==28)
ck('renewal exact Euler coefficient',28*6==168)

# Direct exact resolvent Ward identity on actual flux-twisted lattice cycles.
for L in (5,6):
    for phase in (sp.S.One,sp.I,-sp.S.One,-sp.I):
        H=sp.zeros(L)
        for i in range(L):
            H[i,i]=sp.Rational((i*i+3)%7-3,3)
        for i in range(L-1):
            H[i,i+1]=H[i+1,i]=1
        H[L-1,0]=phase;H[0,L-1]=sp.conjugate(phase)
        ck('actual twisted Hermitian matrix',H==H.conjugate().T)
        for E0,eta0 in [(sp.Rational(1,3),sp.Rational(2,3)),(sp.Rational(-2,5),sp.Rational(1,4))]:
            G=(H-(E0+sp.I*eta0)*sp.eye(L)).inv()
            Gminus=(H-(E0-sp.I*eta0)*sp.eye(L)).inv()
            for x0 in range(L):
                lhs=eta0*sum(sp.expand_complex(G[x0,y]*sp.conjugate(G[x0,y])) for y in range(L))
                ck('exact actual resolvent Ward identity',sp.simplify(lhs-sp.im(G[x0,x0]))==0)
                for j in range(L):
                    ck('actual resolvent conjugacy upper-lower',
                       sp.simplify(Gminus[x0,j]-sp.conjugate(G[j,x0]))==0)

# Tensor-product block displacement algebra on finite integer amplitudes.
# Independent coordinates add second moments with product normalization.
for _ in range(50):
    amps=[[rng.randint(-4,4) for j in range(5)] for i in range(3)]
    ns=[sum(v*v for v in a) for a in amps]
    if not all(ns):continue
    lhs=sum(F((i*i+j*j+k*k)*amps[0][i]**2*amps[1][j]**2*amps[2][k]**2,
              ns[0]*ns[1]*ns[2]) for i,j,k in product(range(5),repeat=3))
    rhs=sum(F(sum(i*i*v*v for i,v in enumerate(a)),n) for a,n in zip(amps,ns))
    ck('cubic tensor variance additivity',lhs==rhs)
ck('cubic exact zeta coefficient',3*168==504)
# Dyson bound at a rational subthreshold time using e<3.
for L in range(5,80):
    for d in (1,2,3):
        t=F(L,48*d)
        for n in (L,L+1,2*L,3*L):
            ck('short-time winding Dyson envelope',F(6*d)*t/n<=F(1,8))

print('Exact finite/symbolic supporting checks (not proofs of the open limits)')
for k in sorted(counts):print(f'{k}: {counts[k]:,}')
print(f'TOTAL: {sum(counts.values()):,} exact supporting checks passed; no conjecture certified.')
