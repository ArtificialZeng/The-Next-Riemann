#!/usr/bin/env python3
"""Round XLII: exact supporting calculations, no conjecture certification."""
from fractions import Fraction as F
from collections import Counter
from itertools import product, combinations_with_replacement
from math import gcd,lcm,factorial,comb,prod
import random

counts=Counter()
def ck(label,v):
    assert v,label
    counts[label]+=1

def rational_circle(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))

# Planar quadruple shell pairing, exact rational unit vectors on a common lattice.
V=set()
for a in range(-8,9):
    for b in range(1,6):
        x,y=rational_circle(F(a,b)); V.add((x,y)); V.add((-x,-y))
V=sorted(V)
q=lcm(*(c.denominator for v in V for c in v))
V=[tuple(int(c*q) for c in v) for v in V]
for x,y in V: ck('exact unit shell',x*x+y*y==q*q)
pairs={}
for i,a in enumerate(V):
    for j in range(i,len(V)):
        b=V[j];s=(a[0]+b[0],a[1]+b[1])
        pairs.setdefault(s,[]).append((i,j))
for s,ps in pairs.items():
    if s!=(0,0):
        ck('nonzero pair sum determines unordered pair',len(ps)==1)
    for i,j in ps:
        for k,l in pairs.get((-s[0],-s[1]),[]):
            a,b,c,d=V[i],V[j],V[k],V[l]
            neg=lambda v:(-v[0],-v[1])
            ck('zero-sum shell pairings', (a==neg(b) and c==neg(d)) or (a==neg(c) and b==neg(d)) or (a==neg(d) and b==neg(c)))

# Exact complex rational arithmetic; phase Fourier coefficients with independent phases.
zero=(F(0),F(0));one=(F(1),F(0))
def ca(x,y):return(x[0]+y[0],x[1]+y[1])
def cm(x,y):return(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def cj(x):return(x[0],-x[1])
def cs(x,c):return(x[0]*c,x[1]*c)
def csum(xs):
    a=zero
    for x in xs:a=ca(a,x)
    return a
def cprod(xs):
    a=one
    for x in xs:a=cm(a,x)
    return a
def pmul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():
            k=tuple(x+y for x,y in zip(i,j))
            C[k]=ca(C.get(k,zero),cm(a,b))
    return {i:x for i,x in C.items() if x!=zero}

rng=random.Random(42)
# Each field value is sum a_i (z_i phase+conjugate); atom b_i=a_i².
# Arbitrary rational complex phases at four marked points.
for r in (1,2,3,4):
  for trial in range(30):
    weights=[F(rng.randrange(1,7),rng.randrange(2,8)) for _ in range(r)]
    phase=[[rational_circle(F(rng.randrange(-7,8),rng.randrange(1,7))) for i in range(r)]for j in range(4)]
    fields=[]
    for j in range(4):
        A={}
        for i in range(r):
            u=[0]*r;u[i]=1;A[tuple(u)]=cs(phase[j][i],weights[i]);u[i]=-1;A[tuple(u)]=cs(cj(phase[j][i]),weights[i])
        fields.append(A)
    z=(0,)*r
    P={z:one}
    for A in fields:P=pmul(P,A)
    direct=P.get(z,zero)
    def cov(i,j):return pmul(fields[i],fields[j]).get(z,zero)
    wick=csum(cm(cov(i,j),cov(k,l))for i,j,k,l in ((0,1,2,3),(0,2,1,3),(0,3,1,2)))
    correction=zero
    for i in range(r):
        for j in (1,2,3):
            k,l=[t for t in (1,2,3)if t!=j]
            v=cprod((phase[0][i],phase[j][i],cj(phase[k][i]),cj(phase[l][i])))
            correction=ca(correction,cs(ca(v,cj(v)),weights[i]**4))
    ck('exact atomic marked fourth moment',direct==ca(wick,cs(correction,-1)) and direct[1]==0)
    # Third moment in independent phase model.
    tri=pmul(pmul(fields[0],fields[1]),fields[2]).get(z,zero)
    ck('three marked phase cancellation',tri==zero)
    # exact one-point variance and correction with unequal weights.
    var=2*sum(w*w for w in weights)
    direct1=pmul(pmul(fields[0],fields[0]),pmul(fields[0],fields[0])).get(z,zero)
    ck('exact one point kurtosis',direct1==(3*var*var-6*sum(w**4 for w in weights),F(0)))

# Sharp example plane wave and 2-mode calibrated variance-one formula.
for i in range(1,100):
    a=F(i,100);b=1-a
    # E of (sqrt(2a) cos)^4=3a²/2; cross from 6 times second moments.
    value=F(3,2)*(a*a+b*b)+6*a*b
    ck('unequal two-mode correction',value==3-F(3,2)*(a*a+b*b))
    ck('strict nondegenerate fourth range',F(3,2)<value<3)

# Exact Q(sqrt(3)) and complex units for a six-shell non-paired resonance.
def ra(a,b):return(a[0]+b[0],a[1]+b[1])
def rm(a,b):return(a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def rn(a):return(-a[0],-a[1])
def qa(a,b):return(ra(a[0],b[0]),ra(a[1],b[1]))
def qm(a,b):return(ra(rm(a[0],b[0]),rn(rm(a[1],b[1]))),ra(rm(a[0],b[1]),rm(a[1],b[0])))
def qn(a):return(rn(a[0]),rn(a[1]))
Z=((F(0),F(0)),(F(0),F(0))); U=((F(1),F(0)),(F(0),F(0)))
omega=((F(-1,2),F(0)),(F(0),F(1,2)))
tri=(U,omega,qm(omega,omega))
ck('equilateral triple zero sum',qa(qa(*tri[:2]),tri[2])==Z)
rot=((F(3,5),F(0)),(F(4,5),F(0)))
six=tri+tuple(qm(rot,v) for v in tri)
s=Z
for v in six:
    s=qa(s,v)
    ck('six point exact unit shell',ra(rm(v[0],v[0]),rm(v[1],v[1]))==(F(1),F(0)))
ck('six point zero sum',s==Z)
for a,b in combinations_with_replacement(six,2):ck('six point no antipodal pair',a!=qn(b))

# Finite generic rational direction selection for actual torus calibration.
# Choose 6 directions, avoiding all signed relations through degree 6;
# test three rational closed geodesic direction marks. Greedy with
# deterministic random rational candidates; each rejected relation finite.
def net_relations(d,maxdeg):
    S=set()
    for k in range(1,maxdeg+1):
        for xs in combinations_with_replacement(range(2*d),k):
            a=[0]*d
            for x in xs:a[x//2]+=1 if x%2==0 else -1
            if any(a): S.add(tuple(a))
    return sorted(S)
dirs=[]
marks=[(1,0),(0,1),(2,3)]
for d in range(1,7):
    relations=[a for a in net_relations(d,6) if a[-1]!=0]
    for trial in range(200):
        cand=rational_circle(F(rng.randrange(-999,1000),rng.randrange(1,1000)))
        v=dirs+[cand]; q=lcm(*(z.denominator for u in v for z in u)); kv=[tuple(int(z*q)for z in u)for u in v]
        good=True
        for a in relations:
            S=(sum(c*x[0]for c,x in zip(a,kv)),sum(c*x[1]for c,x in zip(a,kv)))
            if S==(0,0) or any(m[0]*S[0]+m[1]*S[1]==0 for m in marks):
                good=False;break
        if good:dirs=v;break
    else:raise AssertionError('greedy directions')
q=lcm(*(z.denominator for u in dirs for z in u));kv=[tuple(int(z*q)for z in u)for u in dirs]
for a in net_relations(6,6):
    S=(sum(c*x for c,(x,y)in zip(a,kv)),sum(c*y for c,(x,y)in zip(a,kv)))
    ck('exact torus no short vector resonance',S!=(0,0))
    for w in marks:ck('exact torus no short projected resonance',sum(x*y for x,y in zip(S,w))!=0)
for k in kv:ck('exact torus eigenfrequency',k[0]**2+k[1]**2==q*q)
# Direct independent-phase global moments, for finite N.
for n in range(1,101):
    # each variable sqrt(2/n) cos, variance 1/n, fourth 3/(2n²), sixth 5/(2n³)
    m2=F(1,n);m4=F(3,2*n*n);m6=F(5,2*n**3)
    fourth=n*m4+6*comb(n,2)*m2**2
    sixth=n*m6+(15*n*(n-1))*m4*m2+90*comb(n,3)*m2**3
    ck('finite phase fourth',fourth==3-F(3,2*n))
    ck('finite phase sixth',sixth==15-F(45,2*n)+F(10,n*n))

# Exact radial ODE series: (S_h F')'+S_h F=0, J0 limit.
def radial(h2,k,maxdegree):
    a=[(-k*h2)**j/F(factorial(2*j+1)) for j in range(maxdegree+1)]
    f=[F(1)]
    for n in range(maxdegree):
        f.append(-(sum(4*m*(n+1)*f[m]*a[n+1-m] for m in range(1,n+1))+sum(f[m]*a[n-m]for m in range(n+1)))/F(4*(n+1)**2))
    for n in range(maxdegree):
        ck('radial ODE formal exact coefficient',sum(4*m*(n+1)*f[m]*a[n+1-m]for m in range(1,n+2))+sum(f[m]*a[n-m]for m in range(n+1))==0)
    return f
base=[F((-1)**n,4**n*factorial(n)**2)for n in range(15)]
for k in (-1,1):
    ck('Bessel formal limit', radial(F(0),k,14)==base)
    for den in (2,10,100,1000):
        f=radial(F(1,den*den),k,14)
        # Exact low order coefficients, sign convention K.
        ck('radial first nonconstant coefficient', f[1]==F(-1,4))
        ck('radial quartic with curvature', f[2]==F(1,64)-F(k,96*den*den))
        for n in range(1,15):ck('radial coefficient h² small perturbation',abs(f[n]-base[n])<=F(1,den*den))

# Highest-weight beta-integral exact recurrence and kurtosis.
def Iodd(s):
    out=F(2)
    for j in range(1,s+1):out*=F(2*j,2*j+1)
    return out
for l in range(1,101):
    I=Iodd(l);J=Iodd(2*l)
    ck('sphere beta factorial exact',I==F(2**(2*l+1)*factorial(l)**2,factorial(2*l+1)))
    ck('sphere normalized quartic exact positive',3*J/I**2>0)
    if l>=2:ck('highest-weight kurtosis increasing',3*J/I**2>3*Iodd(2*(l-1))/Iodd(l-1)**2)

# Selected B-screen checks (arithmetic polynomial pullback, not a MEGA sector).
for n in range(0,2000):
    m=n*n+1
    ck('quadratic pullback parity mask', m%2==(n+1)%2 and (n%2==0 or m%4==2))
    # Every odd prime divisor of n²+1 lies in 1 mod4.
    d=2
    while d*d<=m:
        if m%d==0:
            ck('quadratic root accessible primes', d==2 or d%4==1)
            while m%d==0:m//=d
        d+=1
    if m>1:ck('quadratic terminal prime',m==2 or m%4==1)
# Formal norm polynomial θ=√2+√−3+√5; arithmetic in multiquadratic group algebra.
def radmul(A,B):
    C={}
    sq=(2,-3,5)
    for i,x in A.items():
      for j,y in B.items():
        k=i^j
        z=x*y*prod(sq[b] for b in range(3) if (i&j)>>b&1)
        C[k]=C.get(k,0)+z
    return {k:x for k,x in C.items()if x}
def radadd(A,B):
    C=dict(A)
    for k,b in B.items():C[k]=C.get(k,0)+b
    return {k:x for k,x in C.items()if x}
pol=[{0:1}]
for a,b,c in product((-1,1), repeat=3):
    th={1:a,2:b,4:c}
    new=[{}for _ in range(len(pol)+1)]
    for i,v in enumerate(pol):
        new[i]=radadd(new[i],radmul(v,{k:-x for k,x in th.items()}))
        new[i+1]=radadd(new[i+1],v)
    pol=new
ck('degree eight exact norm polynomial',pol==[{0:3600},{},{0:960},{},{0:184},{},{0:-16},{},{0:1}])
for n in range(1,500):
    v=1-16*(30*n)**2+184*(30*n)**4+960*(30*n)**6+3600*(30*n)**8
    ck('degree eight positivity and bad-prime avoidance',v>0 and gcd(v,30)==1)

for label,n in sorted(counts.items()):print(f'{label}: {n:,}')
print(f'TOTAL: {sum(counts.values()):,} exact supporting checks passed; no conjecture certified.')
