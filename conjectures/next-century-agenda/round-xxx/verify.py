#!/usr/bin/env python3
"""Round XXX exact finite calibrations and reproduction; NOT a proof of CFDA."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
import json, math, random
from pathlib import Path
from finite_field_audit import GF, fwht, rank, words, run
from small_threshold_test import run as small_threshold_run

root=Path(__file__).parent
checks=0
def check(c):
    global checks
    assert bool(c)
    checks+=1

# Reproduce all actual field scans and compare exact stored data.
data=run()
saved=json.loads((root/'finite_field_audit.json').read_text())
check(json.loads(json.dumps(data))==saved)
checks+=data['checks']
for row in data['configurations']:
    for n,r in row['RM_evaluation_ranks'].values():check(n==r)
print("Finite-field exact checks/evaluations:",data['checks'], flush=True)
checks+=small_threshold_run()

# Exact general square-field moment identity and Hermitian criterion.
# Independent direct sum versus binary-moment formula.
for m in (2,3,4):
    K=GF(2*m);s=1<<m;q=K.q
    H=[a for a in range(q) if K.sq(a)==a] if m==1 else [a for a in range(q) if a==0 or K.log[a]%(s+1)==0]
    check(len(H)==s)
    rng=random.Random(30100+m)
    sets=[H, rng.sample(range(q),min(s,5)),rng.sample(H,s-1)]
    for A in sets:
        for trial in range(5):
            c=[rng.randrange(q) for a in A]
            # inverse zero trace extension
            vals=[0]*q
            for x in range(q):
                v=0
                for a,ca in zip(A,c):v^=K.mul(ca,K.inv[x^a])
                vals[x]=K.tr[v]
            # powers naive for small q
            def pow_(x,n):
                if n==0:return 1
                return 0 if x==0 else K.exp[(K.log[x]*n)%(q-1)]
            for k in range(q):
                direct=0
                for x,b in enumerate(vals):
                    if b:direct^=pow_(x,k)
                rhs=0
                for a,ca in zip(A,c):
                    for j in range(2*m):
                        if k>>j&1:rhs^=K.mul(pow_(a,k-(1<<j)),pow_(ca,1<<j))
                check(direct==rhs)
    # Weighted family and exact modified-residue parity.
    def trace_H(b):
        z=0
        for j in range(m):z^=pow_(b,1<<j)
        return z
    nonzero_trace_zero=next(b for b in H if b and trace_H(b)==0)
    A=[a for a in H if a]
    c=[K.mul(nonzero_trace_zero,a) for a in A]
    _,out=words(K,A,c);check(all(v.bit_count()%2==0 for v in out))
    delta=next(a for a in range(q) if K.tr[a]==1)
    c[A.index(1)]^=delta
    check(c[A.index(1)]!=0)
    _,out=words(K,A,c);check(sum((-1)**(v.bit_count()%2) for v in out)==0)
print("Hermitian moment and exact residue perturbation checks complete",flush=True)

# Independently compute the slope-equation rank for all m=2..8.
# This is a separate finite check of the all-m theorem; not its proof.
for m in range(2,9):
    H=GF(m);s=H.q
    mask=[sum(H.tr[H.mul(1<<j,H.inv[t])]<<j for j in range(m)) for t in range(s)]
    rows=((mask[a^b]<<(m*a))^(mask[a^b]<<(m*b)) for a in range(s) for b in range(a+1,s))
    r=rank(rows)
    check(m*s-r==2*m-1)
    print("trace-zero slope kernel m",m,"dimension",m*s-r,flush=True)

# Full repeated-pole geometric leakage: reconstruct field values from trace-dual basis.
for d in range(2,9):
    K=GF(d);q=K.q
    # Any field basis of residues is equivalent to an invertible linear bit encoding.
    enc=[sum(K.tr[K.mul(1<<j,u)]<<j for j in range(d)) for u in range(q)]
    check(len(set(enc))==q)
    dec={z:u for u,z in enumerate(enc)}
    for x in range(q+1):
        if x in (0,1):continue
        u=0 if x==q else K.inv[x];v=0 if x==q else K.inv[x^1]
        U,V=dec[enc[u]],dec[enc[v]]
        check((1^U)!=0 and K.mul(V,1^U)==U)
    check(sum(1 for u in range(q) for v in range(q) if (1^u) and K.mul(v,1^u)==u)==q-1)
print("full-monodromy repeated-pole nonlinear identity verified",flush=True)

# Bent Fourier flatness and actual absolute mass bound in even-output actual configurations.
for N in range(2,15,2):
    vals=[(-1)**sum((y>>j&1)*(y>>(j+1)&1) for j in range(0,N,2)) for y in range(1<<N)]
    w=fwht(vals)
    for k,W in enumerate(w):
        check(W==(1<<(N//2))*(-1)**sum((k>>j&1)*(k>>(j+1)&1) for j in range(0,N,2)))
for row in data['configurations']:
    N=row['N']
    if N%2:continue
    mod=row['field_modulus'];d=mod.bit_length()-1;K=GF(d);Q=row['Q'];q=K.q
    _,ws=words(K,row['poles'],row['residues'])
    cnt=Counter(ws);W=fwht([cnt[y] for y in range(1<<N)])
    # Exact sqrt-free bound: sum abs W times uniform upper bound squared comparison.
    mass=sum(abs(w) for w in W[1:])
    rhs=max(0,(1<<N)*Q-Q*Q)
    check((mass*2*(N-1))**2*q>=rhs**2)

# Classical sign-state moments: occupation multisets and normalized symmetric weights.
for M in (2,4,8):
    for t in range(1,min(4,M)+1):
        tuples=list(product(range(M),repeat=t));occ=Counter(tuple(sorted(v)) for v in tuples)
        distinct=[a for a in occ if len(set(a))==t]
        a=F(sum(occ[x] for x in distinct),M**t)
        b=F(len(distinct),len(occ))
        check(a==F(math.prod(M-j for j in range(t)),M**t))
        check(b==F(math.comb(M,t),math.comb(M+t-1,t)))
        check(1-a<=F(t*(t-1),2*M));check(1-b<=F(t*(t-1),M))
        for x in distinct:
            for y in occ:
                # A nonzero sign expectation occurs iff concatenated occupation parity is even.
                match=all(v%2==0 for v in Counter(x+y).values())
                check(match==(x==y))
        # The same normalized weights on the collision-free symmetric block.
        if distinct:
            check(F(occ[distinct[0]],M**t)/a==F(1,len(distinct)))
print("real-sign/Haar moment blocks checked",flush=True)

# Newton / Bonferroni pointwise envelopes for nonlinear counts.
rng=random.Random(4392)
for m in range(1,21):
    for T in range(m+1):
        vals=[F(rng.randrange(9),8) for _ in range(m+1)]
        diff=vals[:];coeff=[]
        for j in range(T+1):
            coeff.append(diff[0]);diff=[v-u for u,v in zip(diff,diff[1:])]
        for k in range(m+1):
            P=sum((coeff[j]*math.comb(k,j) for j in range(T+1)),F(0))
            check(abs(P-vals[k])<=(3**(T+1)+1)*math.comb(k,T+1))
            if k<=T:check(P==vals[k])
            u=sum((-1)**(j-1)*math.comb(k,j) for j in range(1,T+1))
            v=sum((-1)**(j-1)*math.comb(k,j) for j in range(1,T+2))
            check(min(u,v)<=int(k>0)<=max(u,v))

# Check actual joint seed-output character bounds on small fields.
for d in (3,4,5):
    K=GF(d);q=K.q
    for A in ([0,1,2],[0,1,q]):
        res=[1,2,3];xs,w=words(K,A,res);pairs=[(x,y) for x,y in zip(xs,w) if x<q]
        E={0} if q not in A else {0,res[-1]}
        for u in range(q):
            if u in E:continue
            for mask in range(1<<len(A)):
                z=sum((-1)**(K.tr[K.mul(u,x)]+(y&mask).bit_count()) for x,y in pairs)
                # very loose uniform O(N/sqrt q), no floating square-root needed
                check(z*z*q <= (4*len(A)*len(pairs))**2)

# General-p exact Artin Schreier calibration F9, plus subfield collapse F9, F25.
def add(x,y,p):return (x%p+y%p)%p+p*((x//p+y//p)%p)
def mul(x,y,p,nonsquare):
    a,b=x%p,x//p;c,d=y%p,y//p
    return (a*c+nonsquare*b*d)%p+p*((a*d+b*c)%p)
def power(x,n,p,ns):
    out=1
    while n:
        if n&1:out=mul(out,x,p,ns)
        x=mul(x,x,p,ns);n//=2
    return out
def trace(x,p,ns):return add(x,power(x,p,p,ns),p)
for p,ns in [(3,2),(5,2),(7,3)]:
    q=p*p
    for x in range(1,q):
        check(mul(x,power(x,q-2,p,ns),p,ns)==1)
    for x in range(p,q):
        z=0
        for a in range(p):z=add(z,power(add(x,(-a)%p,p),q-2,p,ns),p)
        check(trace(z,p,ns)==0)
        # Legendre product x^p-x in one fixed character coset.
        P=1
        for a in range(p):P=mul(P,add(x,(-a)%p,p),p,ns)
        check(power(P,(q-1)//2,p,ns)==((-1)**((p+1)//2))%p)
counts=[[0]*3 for _ in range(3)]
for x in range(1,9):
    counts[trace(power(x,7,3,2),3,2)][trace(x,3,2)]+=1
check(counts==[[2,0,0],[0,1,2],[0,2,1]])
logs={pow(3,j,7):j%3 for j in range(6)}
counts=[[0]*3 for _ in range(3)]
for x in range(2,7):counts[logs[x]][logs[x-1]]+=1
check(counts==[[0,0,1],[0,1,1],[1,1,0]])

# Even q tower: uniform field construction with a trace-one recursively selected element.
class Tower:
    def __init__(self,k):
        self.k=k
        if k==1:
            self.lo=None;self.u=1;return
        self.lo=Tower(k//2);self.u=self.lo.u<<(k//2)
    def mul(self,x,y):
        if self.k==1:return x&y
        m=self.k//2;mask=(1<<m)-1;a,b=x&mask,x>>m;c,d=y&mask,y>>m
        ac=self.lo.mul(a,c);bd=self.lo.mul(b,d)
        low=ac^self.lo.mul(bd,self.lo.u)
        high=self.lo.mul(a,d)^self.lo.mul(b,c)^bd
        return low|(high<<m)
    def trace(self,x):
        z=x
        for _ in range(self.k-1):z=self.mul(z,z);x^=z
        return x
    def pow(self,x,n):
        v=1
        while n:
            if n&1:v=self.mul(v,x)
            x=self.mul(x,x);n>>=1
        return v
for d in (1,2,4,8,16):
    T=Tower(d);check(T.trace(T.u)==1)
    for x in (range(1,1<<d) if d<16 else random.Random(30).sample(range(1,1<<d),500)):
        check(T.trace(x) in (0,1))
        check(T.mul(x,T.pow(x,(1<<d)-2))==1)
print("Total Round XXX exact supporting checks/evaluations:",checks,flush=True)
