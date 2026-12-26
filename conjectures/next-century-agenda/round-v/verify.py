#!/usr/bin/env python3
"""Exact finite checks for revision, arithmetic square classes and word traces."""
from collections import Counter
from functools import lru_cache
from itertools import product,combinations
from fractions import Fraction as F
import random
counts=Counter()
def ck(name,condition):
    assert condition,name
    counts[name]+=1
def subs(n):
    return [s for s in range(1,1<<n)]
def members(s):
    while s:
        b=s&-s;yield b.bit_length()-1;s^=b
def rank_game(relations,full):
    @lru_cache(None)
    def v(R):
        return min(max([0]+[1+v(T) for T in relations if T!=R and T&R==T and not (T>>x&1)]) for x in members(R))
    return v(full)
def closure_family(q,n,op,k):
    pts=list(product(range(q),repeat=n));idx={t:i for i,t in enumerate(pts)}
    table={xs:idx[tuple(op(*[pts[i][j] for i in xs]) for j in range(n))]
           for xs in product(range(len(pts)),repeat=k)}
    out=[]
    for R in subs(len(pts)):
        mem=list(members(R))
        if all(R>>table[xs]&1 for xs in product(mem,repeat=k)):out.append(R)
    return pts,out,table

for n in range(1,4):
    N=2**n;full=(1<<N)-1
    ck('unrestricted exact minimax rank',rank_game(subs(N),full)==N-1)
    for name,op,k,bound in [('meet',min,2,n),('majority',lambda x,y,z:int(x+y+z>=2),3,sum((2**j)*__import__('math').comb(n,j) for j in range(min(2,n)+1))),('affine',lambda x,y,z:x^y^z,3,n)]:
        pts,rels,table=closure_family(2,n,op,k)
        ck('polymorphism-game upper bound',rank_game(rels,full)<=bound)
        relset=set(rels)
        for R in rels:
            if all((R^(1<<i))==0 or (R^(1<<i)) in relset for i in members(R)):
                mem=list(members(R))
                for xs in product(mem,repeat=k):
                    ck('singleton-deletion Taylor conservativity',table[xs] in xs)
def tour(x,y):
    if x==y:return x
    return x if (x+1)%3==y else y
for i,j in combinations(range(3),2):
    G={(x,y,tour(x,y)) for x in (i,j) for y in (i,j)}
    for a,b in product(G,repeat=2):
        ck('tournament operation-graph preservation',tuple(tour(x,y) for x,y in zip(a,b)) in G)
for n in (1,2):
    pts,rels,table=closure_family(3,n,tour,2);relset=set(rels)
    for R in rels:
        if all((R^(1<<i))==0 or (R^(1<<i)) in relset for i in members(R)):
            for xs in product(list(members(R)),repeat=2):ck('tournament singleton-deletion obstruction',table[xs] in xs)
for n in range(1,9):
    # A lex suffix in binary lex order is upwards closed under coordinate OR.
    for cut in range(2**n):
        for x in range(cut,2**n):
            ck('lex suffix positive clause closure',all((x|(1<<i))>=cut for i in range(n)))
# Full V4 actions on six vertices: three H cosets vs regular plus two fixed.
def comp(p,q):return tuple(p[q[i]] for i in range(len(p)))
def inv(p):return tuple(p.index(i) for i in range(len(p)))
def fix(p):return sum(i==x for i,x in enumerate(p))
Id=tuple(range(6))
a=(0,1,3,2,5,4);b=(1,0,2,3,5,4)
aa=(1,0,3,2,4,5);bb=(2,3,0,1,4,5)
for n in range(0,9):
    for w in product((0,1),repeat=n):
        s=t=Id
        for j in w:s=comp((a,b)[j],s);t=comp((aa,bb)[j],t)
        ck('equal full V4 word characters',fix(s)==fix(t))
ck('V4 unequal joint fixed-point statistic',sum(a[i]==b[i]==i for i in Id)==0 and sum(aa[i]==bb[i]==i for i in Id)==2)
def proper_colour(p):
    c=[None]*len(p)
    for i in range(len(p)):
        if c[i] is not None:continue
        cyc=[];j=i
        while j not in cyc:cyc.append(j);j=p[j]
        for t,x in enumerate(cyc):c[x]=t%2
        if len(cyc)>1 and len(cyc)%2:c[cyc[-1]]=2
    return c
rng=random.Random(26122605)
for case in range(350):
    n=rng.randrange(1,8);r=rng.randrange(1,4)
    ps=[]
    for i in range(r):
        p=list(range(n));rng.shuffle(p);ps.append(tuple(p))
    colors=[proper_colour(p) for p in ps]
    for x in range(n):
        delta=[(c[x]-c[inv(p)[x]])%3 for p,c in zip(ps,colors)]
        ck('controlled fiber commutator fixed-point equivalence',(not any(delta))==all(p[x]==x for p in ps))
        # Verify actual commutator on a fiber coordinate for every z.
        for z in product(range(3),repeat=r):
            xx=x;zz=list(z)
            for i,(p,c) in enumerate(zip(ps,colors)):
                xx=inv(p)[xx];zz[i]=(zz[i]-c[xx])%3
                xx=p[xx];zz[i]=(zz[i]+c[xx])%3
            ck('explicit fiber permutation composition',xx==x and tuple(zz)==tuple((a+b)%3 for a,b in zip(z,delta)))
for n in range(1,5):
    perms=list(__import__('itertools').permutations(range(n)))
    for _ in range(min(24,len(perms)**2)):
        ps=[rng.choice(perms),rng.choice(perms)]
        for x in range(n):
            count=0;total=0
            for bits in product((0,1),repeat=2*n):
                f=[bits[:n],bits[n:]]
                delta=sum(c[x]^c[inv(p)[x]] for c,p in zip(f,ps))%2
                count+=delta==0;total+=1
            ck('random binary-tag joint-statistic identity',2*F(count,total)-1==int(all(p[x]==x for p in ps)))
# Square-class dependence is finite F_2 rank arithmetic, not a check of BL.
def gf2rank(xs):
    b={}
    for x in xs:
        while x:
            i=x.bit_length()-1
            if i in b:x^=b[i]
            else:b[i]=x;break
    return len(b)
for m in range(1,9):
    for _ in range(120):
        xs=[rng.randrange(1<<6) for _ in range(m)]
        dependent=gf2rank(xs)<m
        found=False
        for s in subs(m):
            z=0
            for i in members(s):z^=xs[i]
            if not z:found=True;break
        ck('multiquadratic square-class dependence',found==dependent)
# Exact coefficients in the tilted interval third-moment calculation.
# pi^2 * integral x cos^3(pi x) dx = -(6 + 2/9)/4.
ck('tilted interval cubic-moment derivative coefficient',-F(1,2)*(-F(6,4)-F(2,36))+1==F(16,9))
print('Exact finite supporting checks only; no central conjecture certified by enumeration.')
for k,v in counts.items():print(f'{k}: {v:,}')
print(f'TOTAL: {sum(counts.values()):,} passed')
