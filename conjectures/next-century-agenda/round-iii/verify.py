#!/usr/bin/env python3
"""Exact finite checks of reductions only; not proofs of proposed conjectures."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import random

def rank(rows):
    basis={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in basis:x^=basis[i]
            else:basis[i]=x;break
    return len(basis)

def h(rows,S):
    return F(rank(x for i in S for x in rows[i]),rank(x for y in rows for x in y))

def capacity_count(a,b,u,v,n):
    return sum(comb(n,j)*u**j*v**(n-j)*min(a**j,b**(n-j)) for j in range(n+1))

def edges(a,b,u,v):
    # Every coordinate label includes the summand and GHZ index; edge masks
    # are disjoint on all three legs.
    return [((0,k,i),(0,k,0),(0,k,i)) for k in range(u) for i in range(a)]+[
        ((1,k,0),(1,k,j),(1,k,j)) for k in range(v) for j in range(b)]

def power_edges(E,n):
    return [tuple(tuple(e[leg] for e in seq) for leg in range(3)) for seq in product(E,repeat=n)]

def compatible(code,E):
    C=[{e[i] for e in code} for i in range(3)]
    if any(len(t)!=len(code) for t in C):return False
    return sum(all(e[i] in C[i] for i in range(3)) for e in E)==len(code)

def explicit_code(E,n):
    P=power_edges(E,n)
    groups={}
    for e in P:
        key=tuple((i[0],i[1]) for i in e[0])
        groups.setdefault(key,[]).append(e)
    S=[]
    for es in groups.values():
        I=sorted({e[0] for e in es})
        J=sorted({e[1] for e in es})
        bypair={(e[0],e[1]):e for e in es}
        S.extend(bypair[x,y] for x,y in zip(I,J))
    return P,S

counts={}
def check(topic,condition):
    assert condition,topic
    counts[topic]=counts.get(topic,0)+1

for a,b,u,v in product(range(1,4),range(1,4),range(1,3),range(1,3)):
    E=edges(a,b,u,v)
    for n in (1,2):
        P,S=explicit_code(E,n)
        check('exact explicit matching size',len(S)==capacity_count(a,b,u,v,n))
        check('induced matching',compatible(S,P))
        # Check maskwise slice-count upper bound from distinct first/second labels.
        masks={}
        for e in P:masks.setdefault(tuple((i[0],i[1]) for i in e[0]),[]).append(e)
        check('maskwise slice count',sum(min(len({e[0] for e in es}),len({e[1] for e in es})) for es in masks.values())==len(S))

for a,b,u,v,n in [(1,1,1,1,3),(1,2,1,1,2),(2,1,1,1,2),(2,2,1,1,2),(1,1,1,2,2),(1,1,2,1,2)]:
    P=power_edges(edges(a,b,u,v),n); mx=0
    for mask in range(1<<len(P)):
        S=[e for j,e in enumerate(P) if mask>>j&1]
        valid=compatible(S,P)
        check('exhaustive bound on independently chosen subset',not valid or len(S)<=capacity_count(a,b,u,v,n))
        if valid:mx=max(mx,len(S))
    check('exhaustive maximum',mx==capacity_count(a,b,u,v,n))

check('same-alphabet counterexample',capacity_count(7,11,1,1,2)==16)
for n in range(1,40):
    check('monomial count supermultiplicativity',all(capacity_count(2,3,1,1,n)>=capacity_count(2,3,1,1,j)*capacity_count(2,3,1,1,n-j) for j in range(n+1)))

rng=random.Random(261226)
for case in range(800):
    n=rng.randint(4,30);w=rng.randint(1,5);eta=F(1,rng.randint(3,10))
    X=[[rng.randrange(1,1<<rng.randint(2,10)) for _ in range(rng.randint(1,3))] for _ in range(n)]
    chains=[]
    for _ in range(w):
        idx=list(range(n));rng.shuffle(idx)
        chains.append([frozenset(idx[:i]) for i in range(1,n+1)])
    retained={frozenset(range(n))}
    for chain in chains:
        bins={}
        for S in chain:bins.setdefault(h(X,S)//eta,[]).append(S)
        for group in bins.values():retained.update((group[0],group[-1]))
    check('bounded retained terms',len(retained)<=2*w*(int(1/eta)+1)+1)
    retained=list(retained)
    roles={}
    for i in range(n):roles.setdefault(tuple(i in S for S in retained),[]).append(i)
    Y=[None]*n
    for inds in roles.values():
        tup=[r for i in inds for r in X[i]]
        for i in inds:Y[i]=tup
    check('preserve total rank',rank(x for y in X for x in y)==rank(x for y in Y for x in y))
    for S in retained:check('retained entropy exact',h(X,S)==h(Y,S))
    for chain in chains:
        for S in chain:check('chain-bin compression error',abs(h(X,S)-h(Y,S))<eta)

print('Exact finite supporting checks (not proofs of the conjectures)')
for k,v in counts.items():print(f'{k}: {v:,}')
print(f'TOTAL: {sum(counts.values()):,} passed')
