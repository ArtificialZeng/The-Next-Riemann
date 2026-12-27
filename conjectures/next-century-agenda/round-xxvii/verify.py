#!/usr/bin/env python3
"""Finite exact supporting checks; no conjecture is proved by enumeration."""
from collections import Counter
from fractions import Fraction
from itertools import product, permutations
from math import isqrt

checks = Counter()
def ck(name, ok):
    assert ok, name
    checks[name] += 1

# SU(2) representation identity as Laurent polynomials.
def ch(m): return Counter(range(-m,m+1,2))
def mul(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items(): c[i+j]+=x*y
    return c
for a,b in product(range(26),repeat=2):
    rhs=Counter()
    for j in range(min(a,b)+1): rhs.update(ch(a+b-2*j))
    ck('SU2 Clebsch-Gordan',mul(ch(a),ch(b))==rhs)
# Haar inner products: integrate cos(2theta)=-1/2, other nonzero harmonics zero.
def integ(c): return Fraction(c.get(0,0))-Fraction(c.get(2,0)+c.get(-2,0),2)
for a,b in product(range(40),repeat=2):
    ck('SU2 Haar orthogonality',integ(mul(ch(a),ch(b)))==(a==b))
    ck('reuse model mixed coefficient',Fraction(integ(mul(ch(a),ch(b))),4)+Fraction(3,4)*integ(ch(a))*integ(ch(b))==(Fraction(a==b,4)+Fraction(3*(a==b==0),4)))
# S3 character/Haar coset and wreath cycle products.
G=list(permutations(range(3)))
def sign(g):return (-1)**sum(g[i]>g[j] for i in range(3) for j in range(i+1,3))
def tr(g):return sum(i==g[i] for i in range(3))-1
def compose(g,h):return tuple(g[h[i]] for i in range(3))
for s in (-1,1):
    c=[g for g in G if sign(g)==s]
    ck('S3 coset trace zero',sum(map(tr,c))==0)
    ck('S3 coset character norm',sum(tr(g)**2 for g in c)==(6 if s==1 else 0))
    for g in c:ck('S3 identity character expansion',1+sign(g)+2*tr(g)==6*(g==tuple(range(3))))
C=Counter(compose(g,h) for g,h in product(G,repeat=2))
for g in G:ck('wreath cycle product uniform',C[g]==6)
for g,h in product(G,repeat=2):ck('wreath joint uniform',C[g]*C[h]==36)
# Exact degree-2 prime polynomial calibration over F_q, small prime fields.
# q itself is p here. Quadratic irreducibility by discriminant; for each
# F_{p²} choose a nonsquare d. Store roots of cubics Y³−Y−r by a table.
for p in (5,7,11,13,17,19,23,29,31,37,41,43):
    sq={x*x%p for x in range(p)}
    d=next(x for x in range(1,p) if x not in sq)
    def add(a,b):return ((a[0]+b[0])%p,(a[1]+b[1])%p)
    def neg(a):return (-a[0]%p,-a[1]%p)
    def m(a,b):return ((a[0]*b[0]+d*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    roots=Counter(add(m(m(y,y),y),neg(y)) for y in product(range(p),repeat=2))
    nonsq_roots={d*z*z%p:z for z in range(1,p)}
    def root(u,v):
        D=(u*u-4*v)%p
        if D not in nonsq_roots:return None
        inv2=pow(2,-1,p)
        r=(-u*inv2%p,nonsq_roots[D]*inv2%p)
        ck('quadratic root exact',add(add(m(r,r),m((u,0),r)),(v,0))==(0,0))
        return r
    stats=Counter()
    for u,v in product(range(p),repeat=2):
        r,s=root(u,v),root(u,(v+1)%p)
        if r is None or s is None:continue
        # Branch discriminant 4-27r² nonzero for irreducible degree-2 r
        # except when branch values themselves are nonrational.
        if any(add((4%p,0),neg(m((27%p,0),m(t,t))))==(0,0) for t in (r,s)):continue
        a,b=roots[r]-1,roots[s]-1
        ck('S3 cubic Frobenius trace',a in (-1,0,2) and b in (-1,0,2))
        # q-Frobenius conjugate root has same count.
        ck('root choice invariance',roots[r]==roots[(r[0],-r[1]%p)] and roots[s]==roots[(s[0],-s[1]%p)])
        stats['count']+=1;stats['trace1']+=a;stats['trace2']+=b;stats['double']+=a*b;stats['both_split']+=(a==b==2)
    print('finite-field calibration',p,dict(stats))
# Recompute the actual arithmetic dataset from scratch; compare integer and
# floating output separately, allowing platform-level rounding in float sums.
import json, tempfile, subprocess, sys, math
from pathlib import Path
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    a=Path(tmp)/'data.json'; b=Path(tmp)/'extra.json'
    subprocess.run([sys.executable,str(here/'marked_arithmetic.py'),'--X','100000','--output',str(a),'--extra-output',str(b)],check=True)
    def compare(x,y):
        if isinstance(x,dict):
            ck('data object keys',set(x)-{'runtime_seconds'}==set(y)-{'runtime_seconds'})
            for k in x:
                if k!='runtime_seconds':compare(x[k],y[k])
        elif isinstance(x,list):
            ck('data array length',len(x)==len(y))
            for u,v in zip(x,y):compare(u,v)
        elif isinstance(x,float):ck('descriptive floating checks',math.isclose(x,y,rel_tol=1e-10,abs_tol=1e-10))
        else:ck('exact dataset fields',x==y)
    got=json.loads(a.read_text())
    compare(got,json.loads((here/'marked_arithmetic_data.json').read_text()))
    compare(json.loads(b.read_text()),json.loads((here/'marked_arithmetic_extra.json').read_text()))
    checks['arithmetic exact coefficient assertions (separate script)']+=got['exact_coefficient_checks']
for name,n in checks.items():print(f'{name}: {n:,}')
print(f'TOTAL: {sum(checks.values()):,} passed')
