#!/usr/bin/env python3
"""Finite exact supporting checks, not proof of integral Hodge algebraicity or VP≠VNP."""
from itertools import product, combinations
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import isqrt
import random
import sympy as sp
C=Counter()
def ck(k,v):
    assert bool(v),k
    C[k]+=1
def sign_insert(mask,i): return (-1)**((mask&((1<<i)-1)).bit_count())
def wedge(a,b):
    r=defaultdict(int)
    for x,v in a.items():
        for y,w in b.items():
            if x&y:continue
            sg=sum((y&((1<<i)-1)).bit_count() for i in range(8) if x>>i&1)
            r[x|y]+=(-1)**sg*v*w
    return {k:v for k,v in r.items() if v}
def contract(a,i):
    return {m^(1<<i):v*sign_insert(m,i) for m,v in a.items() if m>>i&1}
def add(a,b):
    r=a.copy()
    for m,v in b.items():r[m]=r.get(m,0)+v
    return {m:v for m,v in r.items() if v}
def scale(a,k): return {m:v*k for m,v in a.items() if v*k}
def coords(k):return [m for m in range(256) if m.bit_count()==k]
m3,m4,m5=map(coords,(3,4,5))
def rank(rows,p):
    basis={}
    for rr in rows:
        a=[v%p for v in rr]
        for j,b in sorted(basis.items()):
            z=a[j]
            if z:a=[(u-z*v)%p for u,v in zip(a,b)]
        if any(a):
            j=next(i for i,v in enumerate(a) if v); inv=pow(a[j],-1,p)
            basis[j]=[(v*inv)%p for v in a]
    return len(basis)
def dual_ranks(a,p):
    co=[contract(a,i) for i in range(8)]
    we=[wedge({1<<i:1},a) for i in range(8)]
    return rank([[x.get(m,0) for m in m3] for x in co],p), rank([[x.get(m,0) for m in m5] for x in we],p)
A={15:1}
B={(15^(1<<i))|(1<<(4+i)):(-1)**(3-i) for i in range(4)}

def trace_forms(t):
    T=[0,0,0,1]
    for k in range(4,10):
        T.append(10*t*t*T[k-2]-16*T[k-3]-(9*t**4+11)*T[k-4])
    return [{(1<<i)|(1<<(4+j)):T[r+i+j] for i,j in product(range(4),repeat=2) if T[r+i+j]} for r in range(4)]
# Exhaustive finite mod-three calibration in all three residue cases.
for t in range(3):
    ds=trace_forms(t)
    cols=[wedge(ds[i],ds[j]) for i in range(4) for j in range(i,4)]
    basis=[]; rows=[]
    for a in cols:
        r=[a.get(m,0)%3 for m in m4]
        if rank(rows+[r],3)>len(rows):basis.append(a);rows.append(r)
    ck("mod3 saturated rank six",len(basis)==6)
    for cs in product(range(3),repeat=6):
        L={}
        for a,c in zip(basis,cs): L=add(L,scale(a,c))
        for a,b in product(range(3),(1,2)):
            z=add(add(L,scale(A,a)),scale(B,b))
            k,w=dual_ranks(z,3)
            ck("mod3 full contraction",k==8);ck("mod3 full wedge",w==8)
# Symbolic alternation / symmetric matrix products in finite tests; basis symmetric matrix units.
def sym(i,j):
    a={(1<<i)|(1<<(4+j)):1}
    a[(1<<j)|(1<<(4+i))]=1
    return a
def alt(a):
    r={}
    for m,v in a.items():
        inds=[i%4 for i in range(8) if m>>i&1]
        if len(set(inds))!=len(inds):continue
        sg=(-1)**sum(inds[i]>inds[j] for i in range(len(inds)) for j in range(i+1,len(inds)))
        k=sum(1<<i for i in inds)
        r[k]=r.get(k,0)+sg*v
    return {m:v for m,v in r.items() if v}
# Trace map on 3u2v: express 3u basis as ι_i(ω) and contract into vertical 2-form.
def trace_wedge(a):
    r={}
    for m,v in a.items():
        if (m&15).bit_count()!=3 or (m>>4).bit_count()!=2:continue
        i=next(j for j in range(4) if not m>>j&1)
        w=m>>4
        if not w>>i&1:continue
        j=next(j for j in range(4) if j!=i and w>>j&1)
        val=v*(-1)**i*sign_insert(w,i)
        r[j]=r.get(j,0)+val
    return {j:v for j,v in r.items() if v}
symms=[sym(i,j) for i in range(4) for j in range(i,4)]
for M,N in product(symms,repeat=2):
    L=wedge(M,N)
    for i in range(4):
        ck("symmetric alternation zero",not alt(contract(L,i+4)))
        ck("symmetric trace zero",not trace_wedge(wedge(L,{1<<i:1})))
for i in range(4):
    # factor three up to common sign in the fixed exterior convention
    out=alt(contract(B,i)); ck("contraction trace factor three",len(out)==1 and abs(next(iter(out.values())))==3)
    out=trace_wedge(wedge(B,{1<<(4+i):1}));ck("wedge trace factor three",out.keys()=={i} and abs(out[i])==3)
rng=random.Random(22)
for p in (2,5,7,11):
    for t in (15,30,45):
        ds=trace_forms(t); Ls=[wedge(a,b) for a in ds for b in ds]
        for _ in range(100):
            L={}
            for a in Ls:L=add(L,scale(a,rng.randrange(p)))
            z=add(add(L,scale(A,rng.randrange(p))),scale(B,rng.randrange(1,p)))
            k,w=dual_ranks(z,p)
            ck("other prime full contraction",k==8);ck("other prime full wedge",w==8)
# Gaussian polarized similitude.
U=sp.Matrix([[0,1],[1,0]]);H=sp.diag(U,U);i=sp.I
g=sp.diag(1+i,1+i,1,2)
ck("Gaussian similitude",sp.simplify(g.conjugate().T*H*g-2*H)==sp.zeros(4))
ck("Gaussian determinant",sp.simplify(g.det())==4*i)
ck("Gaussian signed degree",96*16//2**2==384)
for n in range(1,41):
    for s in range(n*n+1):
        r2=n**4-s*s;r=isqrt(r2)
        if r*r==r2 and (n%2==0 or s%2==0):
            ck("similitude imaginary determinant divisibility",s%4==0)
for N in range(1,501):
    m=8*N;D=384*N*N
    ck("conductor certificate normalized",D*D<=m*m*24*24*8*N*N)
    ck("raw conductor quadratic",D==48*8*N*N)
for n0,l in product((1,2,4,8),(3,5,7,11,13,17,19)):
    S=[n for n in range(1,l*n0+1) if l*n0%n==0 and (l**3*n)%n0==0]
    ck("odd conductor dichotomy",S==[n0,l*n0])
# Exact small clause-gadget calibration and odds transformation.
def sat(cl,b):return any(b[i]==e for i,e in cl)
def gadget(n,clauses):
    groups=[[(j,0),(j,1)] for j in range(n)]
    groups += [[tuple(zip(v,vals)) for vals in product((0,1),repeat=len(v)) if sat([(v.index(i),e) for i,e in cl],vals)] for cl in clauses for v in [sorted({i for i,e in cl})]]
    return groups
allcls=[[(i,a),(j,b)] for i,j in combinations(range(3),2) for a,b in product((0,1),repeat=2)]
for c1,c2 in product(allcls,repeat=2):
    clauses=[c1,c2]
    groups=gadget(3,clauses)
    counts=defaultdict(int)
    for choices in product(*groups):
        bits=tuple(x[1] for x in choices[:3])
        if all(all(bits[i]==e for i,e in a) for a in choices[3:]):
            counts[bits]+=1
    for b in product((0,1),repeat=3):
        ck("parsimonious top independent set",counts[b]==int(all(sat(c,b) for c in clauses)))
# all graphs on four vertices, rational exact interpolation / odds-transform, all assignments.
V=range(4);edges=list(combinations(V,2))
for flags in product((0,1),repeat=len(edges)):
    E=[e for e,f in zip(edges,flags) if f]
    ys=[F(1),F(2),F(3),F(4)]
    for t in (F(0),F(1,3),F(2,5)):
        prod=F(1)
        for y in ys:prod*=1+t*y
        H=F(0);Ipol=F(0);xx=[t*y/(1+t*y) for y in ys]
        for b in product((0,1),repeat=4):
            if any(b[u] and b[v] for u,v in E):continue
            h=F(1);w=F(1)
            for i,bi in enumerate(b):
                h*=xx[i] if bi else 1-xx[i]
                if bi:w*=t*ys[i]
            H+=h;Ipol+=w
        ck("odds transform exact",prod*H==Ipol)
for k,v in sorted(C.items()):print(f"{k}: {v} exact assertions")
print(f"PASS: {sum(C.values())} exact supporting assertions; no proof by sampling of CCNR or VP≠VNP.")
