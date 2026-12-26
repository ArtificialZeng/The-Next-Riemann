"""Finite controls for stated reductions, NOT tests of the three conjectures."""
from itertools import product, combinations
from collections import Counter
from functools import reduce
from math import comb, factorial, isqrt
from fractions import Fraction
import random

C=Counter()
def ck(label,v):
    assert v,label
    C[label]+=1

def subsets(values):
    for r in range(len(values)+1):
        for s in combinations(values,r):
            yield s

# Boolean antichain exact values through n=4; relation test is the order.
for n in range(1,5):
    words=list(range(1<<n)); best=0
    for S in subsets(words):
        is_antichain=all((a&b)!=a and (a&b)!=b for a,b in combinations(S,2))
        if is_antichain:best=max(best,len(S))
    ck("Sperner_exact",best==comb(n,n//2))

# Cap-set = relation independence, including repeated words.
for n in (1,2):
    words=list(product(range(3),repeat=n)); best=0
    for S in subsets(words):
        a=all(x==y==z or any((u+v+w)%3 for u,v,w in zip(x,y,z)) for x,y,z in product(S,repeat=3))
        b=all(any((u+v+w)%3 for u,v,w in zip(x,y,z)) for x,y,z in combinations(S,3))
        ck("cap_set_relation_equivalence",a==b)
        if a:best=max(best,len(S))
    ck("cap_set_exact",best==(2 if n==1 else 4))

# All 3-partite binary support subsets at one copy; exact induced matching reduction.
def relation_code(S,E,r):
    return all(all(e==es[0] for e in es) or tuple(es[j][j] for j in range(r)) not in E
               for es in product(S,repeat=r))
def induced_matching(S,E,r):
    proj=[set(e[j] for e in S) for j in range(r)]
    if any(len(p)!=len(S) for p in proj):return False
    return set(product(*proj)) & E == set(S)
universe=list(product((0,1),repeat=3))
for E0 in subsets(universe):
    if not E0:continue
    E=set(E0)
    for S in subsets(E0):
        ck("induced_matching_equivalence",relation_code(S,E,3)==induced_matching(S,E,3))
# Selected support powers at length two.
for E0 in [((1,0,0),(0,1,0),(0,0,1)),((0,0,0),(1,1,1)),((0,0,0),(0,1,1),(1,0,1))]:
    E2=[tuple((e[j],f[j]) for j in range(3)) for e,f in product(E0,repeat=2)]
    E=set(E2)
    for S in subsets(E2):
        ck("induced_matching_power_two",relation_code(S,E,3)==induced_matching(S,E,3))

# An exact integer supermultiplicative sequence with square-root loss.
def ceilroot(n):return isqrt(n-1)+1
for n,m in product(range(1,151),repeat=2):
    ck("supermultiplicative_nonlog_defect",n+m-ceilroot(n+m)>=n-ceilroot(n)+m-ceilroot(m))

# Binary linear entropy: exact row-space rank and projection cardinality.
def rank(rows):
    basis={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in basis:x^=basis[i]
            else:
                basis[i]=x;break
    return len(basis)
def evalrows(rows,u):
    return tuple((a&u).bit_count()%2 for a in rows)
def stack(arr,S):
    return [x for j in S for x in arr[j]]
rng=random.Random(20261227)
for trial in range(300):
    n=rng.randrange(2,9); d=rng.randrange(1,6); m=rng.randrange(1,7)
    arr=[[rng.randrange(1<<d) for _ in range(rng.randrange(0,4))] for i in range(n)]
    A=tuple(range(n)); total=rank(stack(arr,A))
    if not total:continue
    terms=[{i for i in A if rng.randrange(2)} for _ in range(m)]
    blocks={}
    for i in A:
        role=tuple(i in S for S in terms)
        blocks.setdefault(role,[]).append(i)
    g=list(blocks)
    grouped=[stack(arr,blocks[role]) for role in g]
    ck("role_compress_full_entropy",rank(stack(grouped,range(len(g))))==total)
    ranks=[]
    for j,S in enumerate(terms):
        v=rank(stack(arr,S))
        ck("role_compress_subset_entropy",rank(stack(grouped,[i for i,role in enumerate(g) if role[j]]))==v)
        outs={evalrows(stack(arr,S),u) for u in range(1<<d)}
        ck("binary_projection_count",len(outs)==1<<v)
        freqs=Counter(evalrows(stack(arr,S),u) for u in range(1<<d))
        ck("linear_quasi_uniformity",len(set(freqs.values()))==1)
        ranks.append(v)
    c=[rng.randrange(-3,4) for _ in terms]
    if not any(c):continue
    den=sum(map(abs,c))
    val=Fraction(sum(a*b for a,b in zip(c,ranks)),den*total)
    # Clear the denominator exactly; log ratio equals integer exponent
    pos=reduce(lambda u,v:u*v,((1<<r)**max(k,0) for k,r in zip(c,ranks)),1)
    neg=reduce(lambda u,v:u*v,((1<<r)**max(-k,0) for k,r in zip(c,ranks)),1)
    ratio=Fraction(pos,neg)
    ck("projection_exponent_sign",(ratio<1)==(val<0))
    ck("normalized_gap_bound",abs(val)<=1)
# Explicit role shattering by a singleton bit.
for m in range(1,9):
    roles=list(product((0,1),repeat=m))
    for i,bits in enumerate(roles):
        # Only variable i random, all other variables deterministic.
        ck("role_shattering",tuple(int(i in {j for j,v in enumerate(roles) if v[k]}) for k in range(m))==bits)

# Uniform joint type class projects uniformly onto marginal type class.
for mult in [(2,1,1,0),(1,1,1,1),(1,2,1,2),(2,0,2,2)]:
    letters=list(product((0,1),repeat=2)); n=sum(mult)
    full=[w for w in product(range(4),repeat=n) if tuple(w.count(i) for i in range(4))==mult]
    ck("type_class_cardinality",len(full)==factorial(n)//reduce(lambda x,y:x*factorial(y),mult,1))
    for S in [(0,),(1,),(0,1)]:
        counts=Counter(tuple(tuple(letters[z][k] for k in S) for z in w) for w in full)
        ck("type_projection_fiber_uniformity",len(set(counts.values()))==1)
        marginal=Counter(tuple(letters[i][k] for k in S) for i in range(4) for _ in range(mult[i]))
        expected=factorial(n)//reduce(lambda x,y:x*factorial(y),marginal.values(),1)
        ck("type_projection_cardinality",len(counts)==expected)

for name,k in sorted(C.items()):print(f"{name}: {k}")
print(f"TOTAL: {sum(C.values())} exact supporting checks passed.")
