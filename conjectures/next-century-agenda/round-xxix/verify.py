#!/usr/bin/env python3
"""Exact finite calibrations of CFDA. Not a proof of the conjecture."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
import math
import sympy as sp

checks = 0
def check(cond):
    global checks
    assert bool(cond)
    checks += 1

class GF:
    def __init__(self, d, p):
        self.d, self.p, self.q = d, p, 1 << d
        self.infty = self.q
        # exact irreducibility criterion via all nonzero inverses
        for x in range(1,self.q):
            check(self.mul(x,self.pow(x,self.q-2)) == 1)
    def mul(self,a,b):
        z=0
        while b:
            if b&1: z ^= a
            b >>= 1
            a <<= 1
            if a&self.q: a ^= self.p
        return z
    def pow(self,a,b):
        z=1
        while b:
            if b&1: z=self.mul(z,a)
            a=self.mul(a,a)
            b >>= 1
        return z
    def trace(self,x):
        z=0
        for _ in range(self.d):
            z ^= x
            x=self.mul(x,x)
        check(z in (0,1))
        return z
    def val(self,f,x):
        a,c,e=f
        assert x!=a
        if a==self.infty: return self.mul(c,x)^e
        if x==self.infty: return e
        return self.mul(c,self.pow(x^a,self.q-2))^e
    def signs(self,fs,x):
        return (-1)**self.trace(self.sumfun(fs,x))
    def sumfun(self,fs,x):
        z=0
        for f in fs: z ^= self.val(f,x)
        return z

def parity(y,mask): return (-1)**((y&mask).bit_count()%2)
def walsh(values):
    n=len(values)
    a=list(values); k=1
    while k<n:
        for i in range(0,n,2*k):
            for j in range(i,i+k):
                u,v=a[j],a[j+k]; a[j],a[j+k]=u+v,u-v
        k*=2
    return [v/n for v in a]
def dist_test(K,fs):
    n=len(fs)
    A={f[0] for f in fs}
    U=[x for x in range(K.q+1) if x not in A]
    rows=[sum(K.trace(K.val(f,x))<<i for i,f in enumerate(fs)) for x in U]
    cnt=Counter(rows)
    check(sum(cnt.values())==K.q+1-n)
    vals=[F(cnt[y],len(U)) for y in range(1<<n)]
    b=[sum((v*parity(y,s) for y,v in enumerate(vals)),F(0)) for s in range(1<<n)]
    check(b[0]==1)
    coll=sum((v*v for v in vals),F(0))
    check(coll==sum((v*v for v in b),F(0))/(1<<n))
    check(coll*len(cnt)>=1)
    for s in range(1,1<<n):
        sel=[fs[j] for j in range(n) if s>>j&1]
        poles={f[0] for f in sel}
        # Independent actual degree-two fiber count: enumerate y, not use trace formula.
        C=len(poles)
        for x in range(K.q+1):
            if x in poles: continue
            fx=K.sumfun(sel,x)
            C+=sum(K.mul(y,y)^y==fx for y in range(K.q))
        T=K.q+1-C
        boundary=sum(K.signs(sel,x) for x in A-poles)
        check(b[s]*len(U)==-T-boundary)
        h=len(sel)
        check(T*T<=4*(h-1)**2*K.q)
        check(abs(b[s])*len(U)<=abs(T)+n-h)
    # Full observation pairing, for several nonlinear tests.
    funs=[]
    funs.append([F((y&1)>0) for y in range(1<<n)])
    funs.append([F((y.bit_count()%3)==0) for y in range(1<<n)])
    funs.append([F(((y&1)>0) and ((y>>1).bit_count()%2==1)) for y in range(1<<n)])
    for h in funs:
        w=walsh(h)
        direct=sum((h[y]*(vals[y]-F(1,1<<n)) for y in range(1<<n)),F(0))
        spectral=sum((w[s]*b[s] for s in range(1,1<<n)),F(0))
        check(direct==spectral)
        check(abs(direct)<=max(map(abs,b[1:]))*sum(map(abs,w[1:])))
    # Exact pushforward and puncture-deletion TV estimate.
    if n>=2:
        f2=fs[:-1]
        V=[x for x in range(K.q+1) if x not in {f[0] for f in f2}]
        c2=Counter(sum(K.trace(K.val(f,x))<<j for j,f in enumerate(f2)) for x in V)
        proj=Counter(y&((1<<(n-1))-1) for y in rows)
        tv=sum(abs(F(proj[y],len(U))-F(c2[y],len(V))) for y in range(1<<(n-1)))/2
        check(tv<=F(1,len(V)))
    # Full projective coordinate inversion: f(1/x), explicit transformed marks.
    def invert_point(x):
        if x==K.infty: return 0
        if x==0: return K.infty
        return K.pow(x,K.q-2)
    def invert_mark(f):
        a,c,e=f
        if a==K.infty: return (0,c,e)
        if a==0: return (K.infty,c,e)
        ai=K.pow(a,K.q-2)
        return (ai,K.mul(c,K.mul(ai,ai)),e^K.mul(c,ai))
    trans=[invert_mark(f) for f in fs]
    for x in U:
        for i,f in enumerate(fs):
            check(K.val(f,x)==K.val(trans[i],invert_point(x)))
    return cnt,b

for d,p in [(2,0b111),(3,0b1011),(4,0b10011),(5,0b100101),(6,0b1000011)]:
    K=GF(d,p)
    cnt,b=dist_test(K,[(0,1,0),(K.infty,1,0)])
    if d==2:
        check(cnt==Counter({0:1,3:2}))
        check(b==[1,F(-1,3),F(-1,3),1])
    if d<=3:
        print("two-pole",K.q,dict(sorted(cnt.items())),"moments",[str(v) for v in b])
    for n in range(3,min(7,K.q+1)):
        fs=[(a,(a+1)%(K.q-1)+1,(a*3)%K.q) for a in range(n-1)]+[(K.infty,1,1)]
        dist_test(K,fs)

# Distinct simple poles, full geometric monodromy, exact quadratic subfield obstruction.
for m,p in [(1,0b111),(2,0b10011),(3,0b1000011),(4,0x11b),(5,0x409),(6,0x1053)]:
    K=GF(2*m,p); hq=1<<m
    sub=[a for a in range(K.q) if K.pow(a,hq)==a]
    check(len(sub)==hq)
    sub=set(sub)
    inv=[0]+[K.pow(a,K.q-2) for a in range(1,K.q)]
    traces=[K.trace(a) for a in range(K.q)]
    for x in range(K.q):
        if x in sub: continue
        z=K.pow(x,hq)^x
        check(z!=0 and z in sub)
        total=0; parity_bit=0
        for a in sub:
            total^=inv[x^a]; parity_bit^=traces[inv[x^a]]
        check(total==inv[z])
        check(parity_bit==0 and traces[total]==0)
    # #C counts two lifts over each nonpole; one lift over a pole.
    C=2*(K.q+1-hq)+hq
    check(K.q+1-C==-(K.q+1-hq))
print("quadratic-subfield collapse: m=1..6, all good points")

# Non-subfield additive subspace quotient on actual finite fields.
for d,p in [(4,0b10011),(5,0b100101),(6,0b1000011)]:
    K=GF(d,p); sub={0,1,2,3}
    def L(x):
        z=1
        for a in sub: z=K.mul(z,x^a)
        return z
    derivative=1
    for a in sub-{0}: derivative=K.mul(derivative,a)
    image=Counter(L(x) for x in range(K.q))
    check(len(image)==K.q//len(sub)); check(set(image.values())=={len(sub)})
    for x in range(K.q):
        for y in range(K.q):
            check(L(x^y)==L(x)^L(y))
    cosets=[0,4]
    poles=set.union(*[{b^a for a in sub} for b in cosets])
    cnt=Counter()
    for x in range(K.q):
        if x in poles: continue
        cnt[L(x)]+=1
        for b in cosets:
            lhs=0
            for a in sub: lhs^=K.pow(x^a^b,K.q-2)
            rhs=K.mul(derivative,K.pow(L(x)^L(b),K.q-2))
            check(lhs==rhs)
    check(cnt==Counter({z:len(sub) for z in image if z not in {L(b) for b in cosets}}))
print("non-subfield quotient identities: degrees 4,5,6")
# Exact Toffoli phase identity.
for a,b,c in product((0,1),repeat=3):
    check(4*a*b*c==a+b+c-(a^b)-(a^c)-(b^c)+(a^b^c))

# Exact sharply nonlinear bent-sign Fourier masses and cheap-distinguishing countermodel.
for t in range(1,7):
    n=2*t
    values=[F((-1)**sum((y>>(2*i)&1)*(y>>(2*i+1)&1) for i in range(t))) for y in range(1<<n)]
    w=walsh(values)
    for s,v in enumerate(w):
        expected=F((-1)**sum((s>>(2*i)&1)*(s>>(2*i+1)&1) for i in range(t)),1<<t)
        check(v==expected)
    check(sum(map(abs,w))==1<<t)
# Exact small-bias trace polynomial construction.
K=GF(4,0b10011)
M=5
rows=[sum(K.trace(K.mul(x,K.pow(z,i)))<<i for i in range(M)) for x in range(K.q) for z in range(K.q)]
for mask in range(1,1<<M):
    sm=sum(parity(y,mask) for y in rows)
    roots=0
    for z in range(K.q):
        v=0
        for i in range(M):
            if mask>>i&1: v ^= K.pow(z,i)
        roots += v==0
    check(sm==K.q*roots)
    check(roots<=M-1)

# Quantum algebraic, not floating-point: verify Pauli action and multi-qubit interference.
I=sp.eye(2); X=sp.Matrix([[0,1],[1,0]]); Y=sp.Matrix([[0,-sp.I],[sp.I,0]]); Z=sp.diag(1,-1)
H=sp.Matrix([[1,1],[1,-1]])/sp.sqrt(2); T=sp.diag(1,(1+sp.I)/sp.sqrt(2))
CNOT=sp.Matrix([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]])
def eqmat(A,B):
    check(all(sp.simplify(x)==0 for x in A-B))
eqmat(T.H*X*T,(X-Y)/sp.sqrt(2))
eqmat(T.H*Y*T,(X+Y)/sp.sqrt(2))
eqmat(T.H*Z*T,Z)
# Three-qubit actual interference: H(control), fan-out to two targets,
# T on both, uncompute fan-out, H(control), measure control.
# This generates a nonlinear function on all three input bits.
def cnot3(c,t):
    P=sp.zeros(8)
    for x in range(8):
        y=x^((1<<t) if (x>>c)&1 else 0)
        P[y,x]=1
    return P
FAN=cnot3(2,0)*cnot3(2,1)
HH=sp.kronecker_product(H,I,I)
TT=sp.kronecker_product(I,T,T)
U=HH*FAN*TT*FAN*HH
P=(sp.eye(8)-sp.kronecker_product(Z,I,I))/2
E=sp.simplify(U.H*P*U)
paulis=[I,X,Y,Z]
coeffs=[sp.simplify(sp.trace(sp.kronecker_product(a,b,c)*E)/8) for a,b,c in product(paulis,repeat=3)]
reconstructed=sp.zeros(8)
for j,(a,b,c) in enumerate(product(paulis,repeat=3)):
    reconstructed+=coeffs[j]*sp.kronecker_product(a,b,c)
eqmat(E,reconstructed)
mean=[sp.simplify(E[i,i]) for i in range(8)]
ww=[sp.simplify(sum(mean[i]*parity(i,s) for i in range(8))/8) for s in range(8)]
for s,v in enumerate(ww):
    idx=16*(3 if s&4 else 0)+4*(3 if s&2 else 0)+(3 if s&1 else 0)
    check(sp.simplify(v-coeffs[idx])==0)
    check(v=={0:sp.Rational(1,2),4:-sp.Rational(1,4),7:sp.Rational(1,4)}.get(s,0))
for i in range(8):
    check(mean[i]==sp.Rational(1,2)-sp.Rational(1,4)*parity(i,4)+sp.Rational(1,4)*parity(i,7))
check(sum(abs(v) for v in ww[1:])==sp.Rational(1,2))

# Isolation probabilities by independent enumeration of actual binary affine hashes.
for m in range(1,4):
    universe=range(1<<m)
    for mask in (range(1,1<<(1<<m)) if m<3 else [1,3,7,15,31,63,127,255,85,170,129,195]):
        W=[x for x in universe if mask>>x&1]
        r=(len(W)-1).bit_length()+1
        tot=0; exactly=0; ez=0; ezz=0
        for A in product(universe,repeat=r):
            counts=Counter(sum(((a&x).bit_count()%2)<<j for j,a in enumerate(A)) for x in W)
            for b in range(1<<r):
                z=counts[b]
                tot+=1; exactly+=z==1; ez+=z; ezz+=z*(z-1)
        lam=F(len(W),1<<r)
        check(F(ez,tot)==lam)
        check(F(ezz,tot)==F(len(W)*(len(W)-1),1<<(2*r)))
        check(F(exactly,tot)>=lam-lam*lam>=F(3,16))
# Gate-local polynomial equality over every tested characteristic.
for p in (2,3,5,7,11):
    for g in (lambda a,b:a&b,lambda a,b:a^b,lambda a,b:a|b):
        for u,v,z in product((0,1),repeat=3):
            Ibit=lambda a,x:x if a else 1-x
            val=sum(Ibit(a,u)*Ibit(b,v)*Ibit(g(a,b),z) for a,b in product((0,1),repeat=2))
            check(val%p==int(z==g(u,v)))
check(F(13,16)**10<F(1,2))
# Exact exponent comparisons along d=k^2. The asymptotic proof is in the text.
for k in range(2,121):
    d=k*k
    check(d>=k)
    check(2**k<=2**d)
    if k>=8:
        check(d//4>k)
print("CFDA exact assertions:",checks)
