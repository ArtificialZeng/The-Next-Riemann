# Campaign XXVII Phase 2 — Exact defect basins and Latin repair

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Outcome C — provisional PASS to Phase 3, no SSS+ admission.** The frozen
candidate TwoDefectNormalForm was not refuted and has not been deduced from
the frozen unbounded conjunction. The strongest new structural results are
an exact basin/level-two criterion for the original law, actual all-rank
monotone descent on identical bases over every field, kernel-verified local
lifts of improper Latin-square transitions, and a restricted nonmatroidal
exact barrier showing why unrestricted graph connectivity is insufficient.
The all-rank common-root Latin result uses the published Jacobson–Matthews
global connectivity theorem as an external mathematical ingredient; the
local repair theorems and all-rank descent are independently kernel-checked.
The unconditional kernel theorem latin_rankFour_zeroExcessNormalForm covers every rank-four Latin packing with cap exactly D(p). Field-uniform plateau_no_strict_decrease and plateau_repair_at_own_defect disprove strict one-edge descent outside this subclass while giving a successful plateau repair.
The finite searches below are exact computations (not universal proofs).
No goalposts or frozen statements have changed.

## 1. Exact local-to-global test for the unchanged law

Let b be any square tuple of actual Mathlib bases. Each state p permutes
the n² distinct occurrences into labeled blocks; validity is linear
independence of every block. D(p) is the sum of missing colors; moves may
repartition any two blocks, retaining precisely the union and all other
slots. The existing predicate requires a common rainbow root z and a
valid path from every valid p staying at D≤D(p)+2.

The new equivalence instance_normalForm_iff_descent_levelTwo says precisely:

* Every valid positive-defect p has a path to some strictly lower-defect
  q with all vertices at D≤D(p)+2 (boundedDescent).
* Every pair of valid rainbow vertices has a path at D≤2 (rainbowLevelTwo).

Together these are equivalent to the original fixed-input law (not two
new targets). Necessity takes the common-root paths, reversing one for
the rainbow-pair clause. Sufficiency is strong induction on the natural
defect, followed by a level-two path: subsequent caps are no larger than
the initial cap, and the root exists by starting at the original basis
partition. normalForm_failure_dichotomy negates the equivalence exactly.
It gives the two genuine attacks: a positive-defect basin with no descent
in its allowed component, or two rainbows disconnected at level two.

Symmetric basis exchange is verified directly with change-of-basis
coordinates: the sum of the products of the two reciprocal coefficients
is one, so some term is nonzero in every characteristic. A one-element
swap is valid on both blocks and costs at most one color in each block.
no_strict_three_step_trap proves that for n≥2 some genuinely changed block
is reachable within D(p)+2. This rules out the proposed strict one-step
trap requiring ≥3 for every nontrivial move. It does **not** prove that
some such move reduces defect or that a whole sublevel basin can escape.

## 2. Identical-basis theorem (all ranks and all fields)

With identical bases normalize slots so every block has exactly one
occurrence of each coordinate direction. Thus each direction column is
a permutation of the n source colors. Slot reordering costs zero. A
two-block exchange of any subset of direction columns preserves actual
validity and column permutations.

If a block A duplicates color x while another block B is missing x,
orient one arc per column, from A's color to B's color. Color x has
positive divergence. Some negative-divergence color y is reachable:
if none were reachable, the net outflow of the forward-closed reachable
set would be positive but it has no outgoing edges. A finite simple path
from x to y picks distinct direction columns; swap precisely those
between A and B in **one** two-block move. Internal multiplicities
cancel. At x, A stays represented and B gains x. At y the counts move
from the larger count in B toward the smaller count in A; no increase in
missing colors occurs. Thus D strictly decreases. The existence of
A,B follows from conservation of the n occurrences of each color.

The kernel theorem latin_allRank_monotone_descent proves for every field,
every n, and every valid identical-basis packing a path to a rainbow
at cap D(p). This is not a signed relaxation. The exact kernel theorem
latin_common_root_max_from_rainbows adds the precise level-two
rainbow-pair hypothesis and produces a common root at cap max(D(p),2).

### All-rank mathematical common-root proof using a published theorem

Use the signed proper/improper Latin-square graph of Jacobson–Matthews
(1996), in block-row / direction-column / color coordinates, all pairwise
margins one. An improper cube has a unique negative cell, with cell content
b+s−a (distinct colors). Every regular cell has a single positive color.
To turn it into an actual direction-normal basis partition, retain s
in the bad cell (r,c), choose one of the two regular rows u with a
at direction c, and change that a to b. All direction columns are
permutations. Rows r,u each miss one color and all other rows are actual
rainbows: D=2. Either choice of retained positive and donor row is
legal. The four repairs are connected at cap2 by swapping the retained
positive with the donor or interchanging donors, always in one direction
column. The kernel repair-profile lemmas verify these exact row counts,
choice changes and validity.

For the standard JM move at rows r,u, columns c,d, use +a−b at (r,c),(u,d)
and −a+b at the other two corners. If starting proper, entries are
b,a,a,t. For t=b it is a proper→proper two-direction block exchange.
Otherwise repair the new improper corner (u,d) by retaining t and
compensating in (r,d); the resulting actual packing differs from the
original by swapping just direction c. If starting improper, entries
are b+s−a,a,a,t. The old repair retains s and compensates u at c.
For t=b the destination is proper and is one swap of direction d away.
Otherwise repair the new improper corner by retaining t and compensating
r at d: the two repaired grids coincide. The frozen signed-cube global
connectivity is not assumed as an internal fact: it is the published
theorem linked in firewall.md. Local opening, relocation, finishing,
and repair choice transitions are proved in the new module as
latinRepairProfile_cube_open, latinRepairProfile_cube_relocate,
latinRepairProfile_cube_finish and associated step lemmas. Reversal
handles improper→proper edges. Proper endpoints are their own repairs.

Consequently JM connectivity plus the new verified monotone theorem
mathematically gives the identical-basis all-n common-root cap
max(D(p),2), which is stronger than D(p)+2. The all-n global JM theorem
itself has NOT been formalized in this module; the kernel certificate is
the descent, profile and conditional common-root chain. No assertion
of a new global Latin connectivity theorem. The extension of this proof
to general bases fails: direction swaps are not automatically valid.

### Exact rank-four and higher probes

All normalized rank-four states (24³=13,824), which represent all 24⁴
direction-normal states after a block relabeling, are enumerated by the
reproducible integer script. The graph uses the six block pairs and all
nonempty subsets of columns (modulo global block relabeling). It includes
both cyclic and Klein-four isotopy types, all 24 normalized rainbows,
and every defect through 12. Every state has an exact zero-excess
path to the same normalized target; a simple lexicographic tie-break
gives a decreasing certificate. Block permutations are realizable by
actual two-block moves, with unchanged defect. Independently the kernel proves the 24 exact normalized rainbow endpoints, their zero-defect spanning paths, 24×24 pair coverage, forced fourth-column color, and the lift through actual relabelings (latin_rankFour_rainbows_connected_zero). Combining with the all-rank descent gives latin_rankFour_zeroExcessNormalForm, without relying on the external enumerator or JM. The quotient here does
not discard any labels, change rank, or depend on the field.

An additional exact rank-five endpoint BFS enumerates all 1,344 normalized rainbow states. At D=0 there are 148 normalized components (144 singleton and four of size 300); a D≤2 BFS from the lexicographically first rainbow reaches every rainbow after discovering 106,573 states, at which point it stops rather than enumerating the entire sublevel component. The normalized quotient is exact: swapping a subset containing direction zero and then undoing the whole block swap is the complementary subset move. This is strong finite evidence for the necessity of the two-unit allowance beyond rank four.

Rank 5 and 6: seed 20261231, 100 normalized starting states each, every
one strictly decreases the lex pair (defect, permutation tuple) to a
rainbow, max path lengths 11 and 21, 56 and 67 distinct sinks. These
are positive descent probes, not exhaustive common-root bottleneck
certificates. The distinct sinks illustrate why the finite rank-four
lex tie-break is not itself an all-rank connectivity theorem. Section 2's
all-rank theorem instead uses the directed-cut argument plus the
separately credited classical signed connectivity result.

A separate generic signed-square check enumerated 66 states and
702 directed moves at order 3, and 7,488 states and 114,048 directed
moves at order 4. Every repair has D=0 or 2, the four-repair fibers
are connected, and for every generic signed move there exist endpoint
repairs with all differences inside the two affected blocks. The script
uses transposed row/direction conventions. This finite check is
independent of the external all-rank global connectivity theorem.

## 3. Non-Latin structured exact bottleneck audit

Labels are integers 0,…,n²−1; color is floor(label/n). Repeated vectors
remain distinct occurrences. For a complete finite instance enumerate
every partition into independent blocks by anchoring the least remaining
label. Canonicalize whole-block order, not labels; each such reordering
itself uses a two-block move at unchanged D. Enumerate all n-of-2n splits
of each pair union, retaining both valid blocks. For a fixed rainbow
root compute minimax distance L(p) by relaxing every edge with
max(current bottleneck,D(next)). Exact excess is L(p)−D(p). This computes
the entire graph, not a heuristic. A nonzero maximum would only refute
the law if no common rainbow root works; this distinction matters.
The tests found:

| Field / square family | All valid unordered partitions | Rainbows | Pair-split checks | Max excess to selected root |
|---|---:|---:|---:|---:|
| F2 Fano+coloop | 56,832 | 180 | 11,934,720 | 0 |
| F2 Fano lift | 75,456 | 160 | 15,845,760 | 0 |
| F2 graphic K5 | 20,736 | 40 | 4,354,560 | 2 |
| F2 Kang/Ercan deletion embedding | 113,664 | 428 | 23,869,440 | 0 |
| F2 cographic K3,3 | 97,920 | 344 | 20,563,200 | 0 |
| F3 determinant-three lift | 68,040 | 172 | 14,288,400 | 0 |
| Q same determinant-three lift | 68,256 | 176 | 14,333,760 | 0 |

K5's 16 positive-excess vertices are all rainbow, with excess exactly
two to the chosen root; no positive-defect vertex has positive excess.
The same 0/1 integer configuration in the last two rows has the
J−I rainbow block of determinant −3, singular in F3 yet independent
in Q, explicitly testing characteristic sensitivity. Rational and
ternary computations use exact fraction-free determinant, not floating
point. Matrices, ground-set constructions and all seeds are in the
embedded reproducibility appendix. The Ercan row vectors incorporate
t=15, x=(1,2,4), y=(14,13,11), p=p'=8; copying occurrences does not
identify labels or assert that two different deleted unions are equal.

Exhaustive normalized rank-three inputs (406 F2, 27,495 F3) were also
tested by multi-source minimax to ANY rainbow. All 19,378 F2 and
2,251,953 F3 positive-defect vertices had zero excess. This does not
test prescribed-root rainbow connectivity, which was separately
screened in Phase One. There are actual non-Latin plateaus even at
rank three, so strict local decrease cannot replace the basin criterion.

The field-uniform kernel plateau uses source vectors
(e1,e2,e3), (e3,e2,e1+e2+e3), (e2+e3,e1,e1+e3).
With labels 0,…,8, p0=(013|247|568), p1=(024|137|568),
p2=(046|137|258). Their block determinants are units ±1 over every
field, and their defects are 2,2,0. A direct rainbow move from p0
would have to touch both non-rainbow blocks, leaving 247 fixed.
The eight possible remaining row choices each force a zero determinant
in one block, as proved by the exact integer screen and ring-map lift.
The genuine valid path p0→p1→p2 stays at D≤2. This refutes the
strict-one-edge descent method for general vector bases even over Q,
F2 and F3, not the frozen allowance-two conjecture.

### Exact individual routes (not exhaustive components)

The deterministic bounded beam searches consider all pair splits at
each expanded vertex and retain only valid cap-respecting vertices.
The full route transcripts are checked independently (XOR elimination
for F2, ordinary Leibniz integer determinants for F3/Q), including
label conservation, actual bases, two-block intersection, exact D,
final rainbow and common root for all sampled starts in the same family.

| Family | Rank | Starts with verified paths | Pair-split checks |
|---|---:|---:|---:|
| binary Fano lift | 4 | 5 | 5,040 |
| binary graphic K5 | 4 | 5 | 4,830 |
| binary R10 | 5 | 4 | 52,920 |
| binary cographic K5 | 6 | 4 | 374,220 |
| binary Fano skew lift | 6 | 4 | 381,150 |
| binary Larson square | 9 | 3 | 94,517,280 |
| ternary Fano+two-coloops (integer lift) | 5 | 4 | 46,620 |
| rational same family | 5 | 4 | 39,060 |

For Larson the actual 18 columns and pair of complementary bases are
taken from its Example 1.4; nine square colors alternate the two
basis types. The three starts include the original maximal-defect
basis partition and two shuffled valid partitions, path lengths
36/35/34. The validity computations are exact but their successful
paths cannot establish an entire rank-nine component theorem.
The tests do not claim an exhaustive universal field screen, nor
all Fano embeddings, all graphic/regular matroids or all rank-nine
binary tuples.

## 4. No free graph-only collapse; uncovered degrees

The restricted finite set-system countermodel is wholly nonmatroidal:
19 allowed three-element blocks over nine distinct labeled occurrences
and exactly nine valid partitions. Its actual two-block repartition
graph has rainbow existence and unrestricted connectivity, but two
rainbows have exact connecting saddle D=3 (not merely a failed
heuristic). The kernel enumerates the exact adjacency, gives a cap3
path, and rules out cap2. The system fails matroid exchange, so cannot
refute TwoDefectNormalForm. It also cannot be interpreted as a
matroid's effective packing fiber by ignoring additional unused bases:
the missing exchange bases would themselves extend to a valid packing.
This blocks a proof based only on paths, existence, union conservation,
and abstract graph connectivity, not one genuinely using matroid axioms.

The square→rectangular White projection in Phase One covers k≥r.
For k<r, padding with whole bases may mix the original and buffer
labels in legitimate intermediate blocks. bufferProjection_boundary34
is a concrete rank-four, degree-three example: after one actual
valid swap, the original label counts are (3,4,4,1). Deleting
buffers produces four nonempty partial blocks rather than three bases.
The smaller 2<3 calibration also exists. Degrees 0,1,2 have trivial
quadratic connectivity; the first unresolved projection is 3≤k<r.
An ideal relation after multiplication by buffer monomials is not
the unmultiplied relation without a legitimate cancellation theorem.

## 5. Reproducibility appendix

These exact programs are included as text rather than new tracked
script files, preserving the requested four-document / one-module
scope. Save each indented block as the indicated filename in /tmp,
then run the commands below. Compilers use standard integer arithmetic
and no floating-point rank computations. The programs are empirical
certificates only; every named Lean theorem is separately audited.

### latin4screen2.py

    import itertools, collections, time
    n=4
    P=list(itertools.permutations(range(n))); pi={p:i for i,p in enumerate(P)}
    id=pi[tuple(range(n))]
    pairs=list(itertools.combinations(range(n),2))
    swap={}
    for a,b in pairs:
     for i,p in enumerate(P):
      q=list(p);q[a],q[b]=q[b],q[a];swap[a,b,i]=pi[tuple(q)]
    comp=[[pi[tuple(a[b] for b in q)] for q in P] for a in P]
    inv=[pi[tuple(p.index(i) for i in range(n))] for p in P]
    def normalize(t):
     return tuple(comp[inv[t[0]]][i] for i in t)
    def defect(t):
     return sum(n-len({P[t[j]][i] for j in range(n)}) for i in range(n))
    def neigh(t):
     for a,b in pairs:
      ts=[swap[a,b,i] for i in t]
      for mask in range(2,1<<n,2):
       yield normalize(tuple(ts[j] if mask>>j&1 else t[j] for j in range(n)))
    S=[(id,)+t for t in itertools.product(range(len(P)),repeat=n-1)]
    D={t:defect(t) for t in S}
    R=[t for t in S if D[t]==0]
    print('states',len(S),'rainbow',len(R),'distribution',collections.Counter(D.values()))
    # minimax path to one normalized target (quotient only)
    dist={R[0]:0}; parent={}; heap=[[] for i in range(n*n+1)];heap[0].append(R[0])
    for d,L in enumerate(heap):
     i=0
     while i<len(L):
      t=L[i];i+=1
      if dist[t]!=d:continue
      for u in neigh(t):
       nd=max(d,D[u])
       if nd<dist.get(u,100):
        dist[u]=nd;parent[u]=t;heap[nd].append(u)
    print('reachable',len(dist),'max excess',max(dist[t]-D[t] for t in S),'excess distribution',collections.Counter(dist[t]-D[t] for t in S))
    print('target',R[0], [P[i] for i in R[0]])
    # Can universal potential guide greedy with fixed lex order?
    sinks=[]
    for t in S:
     if not any((D[u],u)<(D[t],t) for u in neigh(t)):
      sinks.append(t)
    print('lex sinks',len(sinks),collections.Counter(D[t] for t in sinks),sinks[:40])
    # potential distance to target + defect?
    def ham(t):
     return sum(P[t[j]][i]!=P[R[0][j]][i] for j in range(n) for i in range(n))
    sinks2=[]
    for t in S:
     if not any((D[u],ham(u),u)<(D[t],ham(t),t) for u in neigh(t)):
      sinks2.append(t)
    print('ham sinks',len(sinks2),collections.Counter(D[t] for t in sinks2),sinks2[:40])
    # parent code one of 6 pairs ×7 nonzero masks, lex descending
    codes=[]
    for a in range(24):
     A=[]
     for b in range(24):
      B=[]
      for c in range(24):
       t=(id,a,b,c)
       found=None
       for z,(i,j) in enumerate(pairs):
        for m in range(1,8):
         u=tuple(swap[i,j,h] if ((m<<1)>>d)&1 else h for d,h in enumerate(t))
         if (D[u],u)<(D[t],t):
          found=z*7+m-1;break
        if found is not None:break
       assert found is not None or t==R[0]
       B.append(found if found is not None else 0)
      A.append(B)
     codes.append(A)
    with open('/tmp/latin4table.txt','w') as f:
     f.write('[\n'+',\n'.join('  ['+','.join('['+','.join(map(str,b))+']' for b in a)+']' for a in codes)+'\n]')
    with open('/tmp/latin4catalogue.txt','w') as f:
     for i,p in enumerate(P):
      q=list(range(n));m=[]
      for j,v in enumerate(p):
       if q[j]==v:continue
       a,b=q[j],v;m.append((a,b));q=[b if x==a else a if x==b else x for x in q]
      assert tuple(q)==p
      s='Equiv.refl _' if not m else '(Equiv.swap '+str(m[0][0])+' '+str(m[0][1])+')'
      for a,b in m[1:]:s='('+s+'.trans (Equiv.swap '+str(a)+' '+str(b)+'))'
      if i<23:f.write('  if i='+str(i)+' then '+s+' else\n')
      else:f.write('  '+s+'\n')
    print('table and catalogue saved')

### latin56probe.py

    import random,itertools,collections
    rng=random.Random(20261231)
    def defect(t):
     n=len(t)
     return sum(n-len({p[i] for p in t}) for i in range(n))
    def best_neighbor(t):
     n=len(t);D=defect(t);best=(D,t)
     for a,b in itertools.combinations(range(n),2):
      ts=[p[:a]+(p[b],)+p[a+1:b]+(p[a],)+p[b+1:] for p in t]
      for mask in range(2,1<<n,2):
       q=tuple(ts[j] if mask>>j&1 else t[j] for j in range(n))
       v=(defect(q),q)
       if v<best:best=v
     return best
    for n in [5,6]:
     hist=collections.Counter(); sinks=set(); lens=[]
     for k in range(100):
      t=(tuple(range(n)),)+tuple(tuple(rng.sample(range(n),n)) for _ in range(n-1))
      steps=0
      while True:
       d,u=best_neighbor(t)
       if u==t:break
       t=u;steps+=1
      hist[d]+=1;sinks.add(t);lens.append(steps)
     print(n,'100 exact seeded greedy paths',dict(hist),'distinct sinks',len(sinks),'max steps',max(lens),'first sink',next(iter(sinks)))

### phase2_signed_jm.py

    from itertools import combinations, product
    from collections import deque, Counter

    def signed_jm_check(n):
        R=range(n); pairs=list(combinations(R,2))
        idx=lambda r,c,s:(r*n+c)*n+s
        initial=tuple(int(s==(r+c)%n) for r,c,s in product(R,repeat=3))
        def repairs(v):
            a=[-1]*(n*n); bad=None
            for r,c in product(R,repeat=2):
                plus=[s for s in R if v[idx(r,c,s)]==1]
                minus=[s for s in R if v[idx(r,c,s)]==-1]
                if minus:
                    assert bad is None and len(minus)==1 and len(plus)==2
                    bad=(r,c,minus[0],plus)
                else:
                    assert len(plus)==1
                    a[r*n+c]=plus[0]
            if bad is None: return [tuple(a)]
            r,c,neg,plus=bad; out=[]
            for keep in plus:
                for d in R:
                    if a[r*n+d]!=neg: continue
                    z=a.copy(); z[r*n+c]=keep; z[r*n+d]=next(s for s in plus if s!=keep)
                    out.append(tuple(z))
            assert len(out)==4
            return out
        catalogue=[]
        for rows,cols,syms,sg in product(pairs,pairs,pairs,[-1,1]):
            changes=tuple((idx(rows[i],cols[j],syms[k]),sg*(-1)**(i+j+k)) for i,j,k in product(range(2),repeat=3))
            outside=tuple(r*n+c for r,c in product(R,repeat=2) if c not in cols)
            catalogue.append((changes,outside))
        seen={initial}; queue=deque([initial]); stats=Counter(); cache={}
        while queue:
            v=queue.popleft(); rv=cache.setdefault(v,repairs(v)); vp=len(rv)==1
            stats['P' if vp else 'I']+=1
            for z in rv:
                assert all(len(set(z[r*n:(r+1)*n]))==n for r in R)
                assert sum(n-len({z[r*n+c] for r in R}) for c in R)==(0 if vp else 2)
                stats['repairs']+=1
            connected={0}; wave=[0]
            for i in wave:
                for j in range(len(rv)):
                    if j not in connected and sum(any(rv[i][r*n+c]!=rv[j][r*n+c] for r in R) for c in R)<=2:
                        connected.add(j); wave.append(j)
            assert len(connected)==len(rv)
            nv=v.count(-1)
            for changes,outside in catalogue:
                nn=nv; ok=True
                for j,inc in changes:
                    x=v[j]+inc
                    if abs(x)>1: ok=False; break
                    nn+=int(x==-1)-int(v[j]==-1)
                if not ok or nn>1: continue
                w=list(v)
                for j,inc in changes: w[j]+=inc
                w=tuple(w)
                if w not in seen: seen.add(w); queue.append(w)
                rw=cache.get(w)
                if rw is None: rw=repairs(w); cache[w]=rw
                stats[('P' if vp else 'I')+('P' if len(rw)==1 else 'I')]+=1
                assert any(all(z[j]==y[j] for j in outside) for z in rv for y in rw)
        return stats
    for n,expected in [(3,Counter(P=12,I=54,PI=216,IP=216,II=270,repairs=228)),(4,Counter(P=576,I=6912,PP=3456,PI=13824,IP=13824,II=82944,repairs=28224))]:
        result=signed_jm_check(n)
        assert result==expected
        print(n,result)

### phase2_rank3trap.py

    from itertools import combinations,combinations_with_replacement,product
    from heapq import heappush,heappop
    def parts(items):
     if not items:yield ();return
     a,*tail=items
     for b in combinations(tail,2):
      for rest in parts(tuple(x for x in tail if x not in b)):yield ((a,*b),)+rest
    P=tuple(parts(tuple(range(9)))); masks=tuple(combinations(range(9),3)); idx={b:i for i,b in enumerate(masks)}
    Q=tuple(tuple(idx[b] for b in p) for p in P)
    D=tuple(sum(3-len({i//3 for i in masks[b]}) for b in q) for q in Q)
    N=tuple(tuple(j for j,t in enumerate(Q) if len(set(q)&set(t))==1) for q in Q)
    def det(v,p):
     a,b,c=v
     return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p
    for p in (2,3):
     vs=tuple(v for v in product(range(p),repeat=3) if next((x for x in v if x),0)==1)
     bs=tuple(b for b in combinations(vs,3) if det(b,p))
     total=0; local=None; trap=None; gaps={}
     for A,B in combinations_with_replacement(bs,2):
      V=((1,0,0),(0,1,0),(0,0,1))+A+B
      v=tuple(bool(det(tuple(V[i] for i in b),p)) for b in masks)
      ok=tuple(all(v[b] for b in q) for q in Q)
      R=[j for j in range(280) if ok[j] and D[j]==0]
      dist={j:0 for j in R}; queue=[(0,j) for j in R]
      while queue:
       cost,u=heappop(queue)
       if dist[u]!=cost:continue
       for t in N[u]:
        if ok[t] and max(cost,D[t])<dist.get(t,100):
         dist[t]=max(cost,D[t]);heappush(queue,(dist[t],t))
      for j in range(280):
       if ok[j] and D[j]>0:
        gap=dist.get(j,100)-D[j];gaps[(D[j],gap)]=gaps.get((D[j],gap),0)+1
        if gap>0 and trap is None:trap=(V,P[j],D[j],gap)
        if local is None and all(not ok[t] or D[t]>=D[j] for t in N[j]):
         local=(V,P[j],D[j],len([t for t in N[j] if ok[t]]))
      total+=1
     print(p,total,'gaps',gaps,'local',local,'trap',trap,flush=True)

### phase2_structured.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <map>
    #include <numeric>
    #include <queue>
    #include <random>
    #include <set>
    #include <sstream>
    #include <unordered_map>
    #include <vector>
    using namespace std; using M=__uint128_t; using S=vector<M>;
    int n; vector<int> V; uint32_t seed=0x79d4a621;
    uint32_t rnd(){seed=1664525u*seed+1013904223u;return seed>>16;}
    int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
    int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
    vector<int> bits(M x){vector<int> a;while(x){int j=first(x);a.push_back(j);x^=M(1)<<j;}return a;}
    bool independent(vector<int> a){int r[9]={};for(int x:a){while(x){int j=31-__builtin_clz((unsigned)x);if(r[j])x^=r[j];else{r[j]=x;break;}}if(!x)return false;}return true;}
    struct MH{size_t operator()(M x)const{return (uint64_t)x^((uint64_t)(x>>64)*0x9e3779b97f4a7c15ULL);}};
    struct Info{int d;bool valid;};unordered_map<M,Info,MH> cache;
    Info info(M m){auto it=cache.find(m);if(it!=cache.end())return it->second;auto a=bits(m);vector<int>w;int colors=0;for(int i:a){colors|=1<<(i/n);w.push_back(V[i]);}Info x{n-__builtin_popcount((unsigned)colors),independent(w)};cache[m]=x;return x;}
    int defect(const S &P){int d=0;for(M m:P)d+=info(m).d;return d;}
    int targetdist(const S&P,const S&R){int d=n*n;for(M a:P){int k=0;for(M b:R)k=max(k,pc(a&b));d-=k;}return d;}
    void print(const S&P){for(M m:P){cout<<"[";for(int j:bits(m))cout<<j<<",";cout<<"]";}cout<<" D="<<defect(P)<<"\n";}
    S mono(){S p;for(int c=0;c<n;c++)p.push_back(((M(1)<<n)-1)<<(n*c));return p;}
    S perturb(S P,int reps){for(int t=0;t<reps;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(P[i]),b=bits(P[j]);M f=(M(1)<<a[rnd()%n])|(M(1)<<b[rnd()%n]);M x=P[i]^f,y=P[j]^f;if(info(x).valid&&info(y).valid){P[i]=x;P[j]=y;sort(P.begin(),P.end());}}return P;}
    uint64_t checks=0;
    template<class Callback> void neighbors(const S&P,int cap,Callback cb){int d=defect(P);
     for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=P[i]|P[j];auto a=bits(u);int untouched=d-info(P[i]).d-info(P[j]).d;
     unsigned x=(1u<<n)-1, lim=1u<<(2*n);
     for(;x<lim;){if(x&1){M m=0;for(int z=0;z<2*n;z++)if(x>>z&1)m|=M(1)<<a[z];M k=u^m;++checks;
     auto im=info(m),ik=info(k);int dn=untouched+im.d+ik.d;if(dn<=cap&&im.valid&&ik.valid){S Q=P;Q[i]=m;Q[j]=k;sort(Q.begin(),Q.end());if(Q!=P)cb(Q,dn);}}
     unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}}
    }
    struct Node{S state;int parent,d,score;};struct Item{int score,i; bool operator<(const Item&o)const{return score>o.score||(score==o.score&&i>o.i);}};
    bool search(S P,const S*target,int limit,int beam,S*out){int cap=defect(P)+2;vector<Node>L{{P,-1,defect(P),0}};priority_queue<Item>Q;Q.push({0,0});set<S> seen{P};int expanded=0;uint64_t before=checks;
     while(!Q.empty()&&expanded<limit){int id=Q.top().i;Q.pop();S cur=L[id].state;int d=L[id].d;
     if((target&&cur==*target)||(!target&&d==0)){vector<int>path;for(int k=id;k>=0;k=L[k].parent)path.push_back(k);reverse(path.begin(),path.end());cout<<"SUCCESS depth="<<path.size()-1<<" expanded="<<expanded<<" all_pair_splits="<<checks-before<<" cap="<<cap<<"\n";for(int k:path)print(L[k].state);if(out)*out=cur;return true;}
     ++expanded;vector<pair<int,S>>best;
     neighbors(cur,cap,[&](const S&s,int nd){if(seen.count(s))return;int score=target?8*targetdist(s,*target)+nd:nd;
     if((int)best.size()>=beam&&score>best.back().first)return;auto ptr=make_pair(score,s);auto it=lower_bound(best.begin(),best.end(),ptr);if(it!=best.end()&&*it==ptr)return;best.insert(it,ptr);if((int)best.size()>beam)best.pop_back();});
     for(auto &[score,s]:best)if(seen.insert(s).second){int k=L.size();L.push_back({s,id,defect(s),score});Q.push({score,k});}
     }
     cout<<"INCOMPLETE expanded="<<expanded<<" all_pair_splits="<<checks-before<<" cap="<<cap<<" open="<<Q.size()<<"\n";return false;}
    vector<int> choose(vector<int> pool){while(true){vector<int>w;while((int)w.size()<n){int x=pool[rnd()%pool.size()];if(find(w.begin(),w.end(),x)==w.end())w.push_back(x);}if(independent(w))return w;}}
    vector<int> graphic(int r){vector<int>x;for(int i=0;i<=r;i++)for(int j=i+1;j<=r;j++)x.push_back((i?1<<(i-1):0)^(j?1<<(j-1):0));return x;}
    vector<int> cographicK5(){vector<int> c(10);vector<pair<int,int>>e;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)e.push_back({i,j});int k=0;for(int t=0;t<10;t++)if(e[t].first!=0){auto[i,j]=e[t];c[t]|=1<<k;c[i-1]|=1<<k;c[j-1]|=1<<k;k++;}return c;}
    vector<int> larson(){const char* rows[]={"001100010101000000","010101000000110000","000000110000010101","111100000000000000","001111000000000000","000000111100000000","000000110011000000","000000000000111100","000000000000110011"};vector<int>w,v;for(int j=0;j<18;j++){int x=0;for(int i=0;i<9;i++)if(rows[i][j]=='1')x|=1<<i;v.push_back(x);}set<int>B={0,1,2,6,7,8,12,13,14};for(int j:B)w.push_back(v[j]);for(int j=0;j<18;j++)if(!B.count(j))w.push_back(v[j]);assert(independent(vector<int>(w.begin(),w.begin()+9)));assert(independent(vector<int>(w.begin()+9,w.end())));return w;}
    void run(string name,int r,vector<int> pool,int trials,int lim,int beam,bool squareLarson=false){n=r;V.clear();cache.clear();checks=0;for(int i=0;i<n;i++){vector<int>w;if(squareLarson){if(i%2==0)w=vector<int>(pool.begin(),pool.begin()+n);else w=vector<int>(pool.begin()+n,pool.end());}else w=choose(pool);assert(independent(w));V.insert(V.end(),w.begin(),w.end());}
    cout<<"CASE "<<name<<" rank="<<n<<" seed_state="<<seed<<" matrices=";for(int x:V)cout<<x<<",";cout<<"\n";S root;S p=mono();search(p,nullptr,lim,beam,&root);if(root.empty())return;
     for(int t=0;t<trials;t++){S start=perturb(mono(),50+10*t);cout<<"START "<<t<<"\n";print(start);search(start,&root,lim,beam,nullptr);}
     cout<<"TOTAL pair_splits="<<checks<<" cache="<<cache.size()<<"\n";}
    int main(){vector<int>f4;for(int x=1;x<8;x++){f4.push_back(x);f4.push_back(x|8);}f4.push_back(8);
     run("Fano-lift",4,f4,4,100,16);run("K5",4,graphic(4),4,100,16);
     vector<int>r10;for(int x=1;x<32;x++)if(__builtin_popcount((unsigned)x)==3)r10.push_back(x);run("R10",5,r10,3,70,12);
     run("K5-cographic",6,cographicK5(),3,70,8);
     vector<int>skew;for(int x=1;x<8;x++){skew.push_back(x);skew.push_back(x<<3);skew.push_back(x^(x<<3));}skew.push_back(1^16);run("Fano-skew",6,skew,3,70,8);
     run("Larson-square",9,larson(),2,40,4,true);return 0;}

### phase2_structured_exact.cpp

    #define main structured_route_main
    #include "phase2_structured.cpp"
    #undef main
    void enumParts(M U,S P,map<S,int>&D){
     if(!U){sort(P.begin(),P.end());D.emplace(P,defect(P));return;}
     if(P.size()==3){if(info(U).valid){P.push_back(U);enumParts(0,P,D);}return;}
     auto a=bits(U);unsigned x=(1<<n)-1,lim=1u<<a.size();
     while(x<lim){if(x&1){M b=0;for(int j=0;j<(int)a.size();j++)if(x>>j&1)b|=M(1)<<a[j];if(info(b).valid){auto R=P;R.push_back(b);enumParts(U^b,R,D);}}
     unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;
     }
    }
    void exact(string name,vector<int> vec){
     n=4;V=vec;cache.clear();checks=0;
     map<S,int>D;enumParts((M(1)<<16)-1,{},D);
     S R;for(auto &[P,d]:D)if(d==0){R=P;break;}assert(!R.empty());
     map<S,int> dist{{R,0}};vector<vector<S>>buckets(13);buckets[0].push_back(R);int gap=0,aboveZero=0;long hist[13]={};
     for(int d=0;d<=12;d++){while(!buckets[d].empty()){S P=buckets[d].back();buckets[d].pop_back();if(dist[P]!=d)continue;
       int delta=d-D.at(P);gap=max(gap,delta);aboveZero+=(delta>0);hist[D.at(P)]++;
       if(delta>2){cout<<"OBSTRUCTION "<<name<<" max="<<d<<" own="<<D[P]<<"\n";print(P);exit(1);}
       neighbors(P,12,[&](const S&Q,int nd){assert(D.count(Q)&&D.at(Q)==nd);int ndist=max(d,nd);auto it=dist.find(Q);if(it==dist.end()||ndist<it->second){dist[Q]=ndist;buckets[ndist].push_back(Q);}});
     }}
     assert(dist.size()==D.size());cout<<"EXACT "<<name<<" total="<<D.size()<<" maxgap="<<gap<<" positivegap="<<aboveZero<<" pair_splits="<<checks<<" histogram=";for(long x:hist)cout<<x<<",";cout<<"\n";
    }
    int main(){
     exact("Fano-plus-coloop",{1,2,4,8,3,5,7,8,1,3,6,8,2,5,6,8});
     exact("Fano-lift",{11,7,4,14,2,6,10,3,4,2,8,15,4,15,1,2});
     exact("K5",{8,1,4,3,2,8,5,9,3,9,12,8,8,12,10,5});
     exact("Kang-two-deletions-square",{8,1,2,4,15,14,13,11,8,1,14,2,8,13,4,11});
    }

### phase2_structured_k33.cpp

    #define main structured_route_main
    #include "phase2_structured.cpp"
    #undef main
    void enumParts(M U,S P,map<S,int>&D){
     if(!U){sort(P.begin(),P.end());D.emplace(P,defect(P));return;}
     if(P.size()==3){if(info(U).valid){P.push_back(U);enumParts(0,P,D);}return;}
     auto a=bits(U);unsigned x=(1<<n)-1,lim=1u<<a.size();
     while(x<lim){if(x&1){M b=0;for(int j=0;j<(int)a.size();j++)if(x>>j&1)b|=M(1)<<a[j];if(info(b).valid){auto R=P;R.push_back(b);enumParts(U^b,R,D);}}
     unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;
     }
    }
    void exact(string name,vector<int> vec){
     n=4;V=vec;cache.clear();checks=0;
     map<S,int>D;enumParts((M(1)<<16)-1,{},D);
     S R;for(auto &[P,d]:D)if(d==0){R=P;break;}assert(!R.empty());
     map<S,int> dist{{R,0}};vector<vector<S>>buckets(13);buckets[0].push_back(R);int gap=0,aboveZero=0;long hist[13]={};
     for(int d=0;d<=12;d++){while(!buckets[d].empty()){S P=buckets[d].back();buckets[d].pop_back();if(dist[P]!=d)continue;
       int delta=d-D.at(P);gap=max(gap,delta);aboveZero+=(delta>0);hist[D.at(P)]++;
       if(delta>2){cout<<"OBSTRUCTION "<<name<<" max="<<d<<" own="<<D[P]<<"\n";print(P);exit(1);}
       neighbors(P,12,[&](const S&Q,int nd){assert(D.count(Q)&&D.at(Q)==nd);int ndist=max(d,nd);auto it=dist.find(Q);if(it==dist.end()||ndist<it->second){dist[Q]=ndist;buckets[ndist].push_back(Q);}});
     }}
     assert(dist.size()==D.size());cout<<"EXACT "<<name<<" total="<<D.size()<<" maxgap="<<gap<<" positivegap="<<aboveZero<<" pair_splits="<<checks<<" histogram=";for(long x:hist)cout<<x<<",";cout<<"\n";
    }
    int main(){exact("K33-cographic",{15,5,3,1,10,12,4,1,15,10,2,4,5,3,8,2});return 0;}

### phase2_structured_k5gaps.cpp

    #define main structured_route_main
    #include "phase2_structured.cpp"
    #undef main
    void enumParts(M U,S P,map<S,int>&D){
     if(!U){sort(P.begin(),P.end());D.emplace(P,defect(P));return;}
     if(P.size()==3){if(info(U).valid){P.push_back(U);enumParts(0,P,D);}return;}
     auto a=bits(U);unsigned x=(1<<n)-1,lim=1u<<a.size();
     while(x<lim){if(x&1){M b=0;for(int j=0;j<(int)a.size();j++)if(x>>j&1)b|=M(1)<<a[j];if(info(b).valid){auto R=P;R.push_back(b);enumParts(U^b,R,D);}}
     unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;
     }
    }
    void exact(string name,vector<int> vec){
     n=4;V=vec;cache.clear();checks=0;
     map<S,int>D;enumParts((M(1)<<16)-1,{},D);
     S R;for(auto &[P,d]:D)if(d==0){R=P;break;}assert(!R.empty());
     map<S,int> dist{{R,0}};vector<vector<S>>buckets(13);buckets[0].push_back(R);int gap=0,aboveZero=0;long hist[13]={};
     for(int d=0;d<=12;d++){while(!buckets[d].empty()){S P=buckets[d].back();buckets[d].pop_back();if(dist[P]!=d)continue;
       int delta=d-D.at(P);if(delta>0){cout<<"GAP "<<delta<<" ";print(P);}gap=max(gap,delta);aboveZero+=(delta>0);hist[D.at(P)]++;
       if(delta>2){cout<<"OBSTRUCTION "<<name<<" max="<<d<<" own="<<D[P]<<"\n";print(P);exit(1);}
       neighbors(P,12,[&](const S&Q,int nd){assert(D.count(Q)&&D.at(Q)==nd);int ndist=max(d,nd);auto it=dist.find(Q);if(it==dist.end()||ndist<it->second){dist[Q]=ndist;buckets[ndist].push_back(Q);}});
     }}
     assert(dist.size()==D.size());cout<<"EXACT "<<name<<" total="<<D.size()<<" maxgap="<<gap<<" positivegap="<<aboveZero<<" pair_splits="<<checks<<" histogram=";for(long x:hist)cout<<x<<",";cout<<"\n";
    }
    int main(){exact("K5",{8,1,4,3,2,8,5,9,3,9,12,8,8,12,10,5});return 0;}

### phase2_structured_fields.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <map>
    #include <numeric>
    #include <queue>
    #include <random>
    #include <set>
    #include <sstream>
    #include <unordered_map>
    #include <vector>
    using namespace std; using M=__uint128_t; using S=vector<M>;
    int n; vector<int> V; uint32_t seed=0x79d4a621;
    uint32_t rnd(){seed=1664525u*seed+1013904223u;return seed>>16;}
    int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
    int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
    vector<int> bits(M x){vector<int> a;while(x){int j=first(x);a.push_back(j);x^=M(1)<<j;}return a;}
    // field=3 tests exact integer determinant modulo 3; field=0 tests Q.
    int field=0;
    bool independent(vector<int> a){
     int64_t A[9][9]={};int r=a.size();
     for(int i=0;i<r;i++)for(int j=0;j<r;j++)A[i][j]=(a[j]>>i)&1;
     int64_t den=1;
     for(int i=0;i<r-1;i++){
      int row=i;while(row<r&&A[row][i]==0)row++;
      if(row==r)return false;
      if(row!=i)for(int j=i;j<r;j++)swap(A[i][j],A[row][j]);
      for(int k=i+1;k<r;k++)for(int j=i+1;j<r;j++){
        int64_t t=A[k][j]*A[i][i]-A[k][i]*A[i][j];
        assert(t%den==0);A[k][j]=t/den;
      }
      for(int k=i+1;k<r;k++)A[k][i]=0;
      den=A[i][i];
     }
     int64_t d=A[r-1][r-1];
     return field==0?d!=0:d%field!=0;
    }
    struct MH{size_t operator()(M x)const{return (uint64_t)x^((uint64_t)(x>>64)*0x9e3779b97f4a7c15ULL);}};
    struct Info{int d;bool valid;};unordered_map<M,Info,MH> cache;
    Info info(M m){auto it=cache.find(m);if(it!=cache.end())return it->second;auto a=bits(m);vector<int>w;int colors=0;for(int i:a){colors|=1<<(i/n);w.push_back(V[i]);}Info x{n-__builtin_popcount((unsigned)colors),independent(w)};cache[m]=x;return x;}
    int defect(const S &P){int d=0;for(M m:P)d+=info(m).d;return d;}
    int targetdist(const S&P,const S&R){int d=n*n;for(M a:P){int k=0;for(M b:R)k=max(k,pc(a&b));d-=k;}return d;}
    void print(const S&P){for(M m:P){cout<<"[";for(int j:bits(m))cout<<j<<",";cout<<"]";}cout<<" D="<<defect(P)<<"\n";}
    S mono(){S p;for(int c=0;c<n;c++)p.push_back(((M(1)<<n)-1)<<(n*c));return p;}
    S perturb(S P,int reps){for(int t=0;t<reps;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(P[i]),b=bits(P[j]);M f=(M(1)<<a[rnd()%n])|(M(1)<<b[rnd()%n]);M x=P[i]^f,y=P[j]^f;if(info(x).valid&&info(y).valid){P[i]=x;P[j]=y;sort(P.begin(),P.end());}}return P;}
    uint64_t checks=0;
    template<class Callback> void neighbors(const S&P,int cap,Callback cb){int d=defect(P);
     for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=P[i]|P[j];auto a=bits(u);int untouched=d-info(P[i]).d-info(P[j]).d;
     unsigned x=(1u<<n)-1, lim=1u<<(2*n);
     for(;x<lim;){if(x&1){M m=0;for(int z=0;z<2*n;z++)if(x>>z&1)m|=M(1)<<a[z];M k=u^m;++checks;
     auto im=info(m),ik=info(k);int dn=untouched+im.d+ik.d;if(dn<=cap&&im.valid&&ik.valid){S Q=P;Q[i]=m;Q[j]=k;sort(Q.begin(),Q.end());if(Q!=P)cb(Q,dn);}}
     unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}}
    }
    struct Node{S state;int parent,d,score;};struct Item{int score,i; bool operator<(const Item&o)const{return score>o.score||(score==o.score&&i>o.i);}};
    bool search(S P,const S*target,int limit,int beam,S*out){int cap=defect(P)+2;vector<Node>L{{P,-1,defect(P),0}};priority_queue<Item>Q;Q.push({0,0});set<S> seen{P};int expanded=0;uint64_t before=checks;
     while(!Q.empty()&&expanded<limit){int id=Q.top().i;Q.pop();S cur=L[id].state;int d=L[id].d;
     if((target&&cur==*target)||(!target&&d==0)){vector<int>path;for(int k=id;k>=0;k=L[k].parent)path.push_back(k);reverse(path.begin(),path.end());cout<<"SUCCESS depth="<<path.size()-1<<" expanded="<<expanded<<" all_pair_splits="<<checks-before<<" cap="<<cap<<"\n";for(int k:path)print(L[k].state);if(out)*out=cur;return true;}
     ++expanded;vector<pair<int,S>>best;
     neighbors(cur,cap,[&](const S&s,int nd){if(seen.count(s))return;int score=target?8*targetdist(s,*target)+nd:nd;
     if((int)best.size()>=beam&&score>best.back().first)return;auto ptr=make_pair(score,s);auto it=lower_bound(best.begin(),best.end(),ptr);if(it!=best.end()&&*it==ptr)return;best.insert(it,ptr);if((int)best.size()>beam)best.pop_back();});
     for(auto &[score,s]:best)if(seen.insert(s).second){int k=L.size();L.push_back({s,id,defect(s),score});Q.push({score,k});}
     }
     cout<<"INCOMPLETE expanded="<<expanded<<" all_pair_splits="<<checks-before<<" cap="<<cap<<" open="<<Q.size()<<"\n";return false;}
    vector<int> choose(vector<int> pool){while(true){vector<int>w;while((int)w.size()<n){int x=pool[rnd()%pool.size()];if(find(w.begin(),w.end(),x)==w.end())w.push_back(x);}if(independent(w))return w;}}
    vector<int> graphic(int r){vector<int>x;for(int i=0;i<=r;i++)for(int j=i+1;j<=r;j++)x.push_back((i?1<<(i-1):0)^(j?1<<(j-1):0));return x;}
    vector<int> cographicK5(){vector<int> c(10);vector<pair<int,int>>e;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)e.push_back({i,j});int k=0;for(int t=0;t<10;t++)if(e[t].first!=0){auto[i,j]=e[t];c[t]|=1<<k;c[i-1]|=1<<k;c[j-1]|=1<<k;k++;}return c;}
    vector<int> larson(){const char* rows[]={"001100010101000000","010101000000110000","000000110000010101","111100000000000000","001111000000000000","000000111100000000","000000110011000000","000000000000111100","000000000000110011"};vector<int>w,v;for(int j=0;j<18;j++){int x=0;for(int i=0;i<9;i++)if(rows[i][j]=='1')x|=1<<i;v.push_back(x);}set<int>B={0,1,2,6,7,8,12,13,14};for(int j:B)w.push_back(v[j]);for(int j=0;j<18;j++)if(!B.count(j))w.push_back(v[j]);assert(independent(vector<int>(w.begin(),w.begin()+9)));assert(independent(vector<int>(w.begin()+9,w.end())));return w;}
    void run(string name,int r,vector<int> pool,int trials,int lim,int beam,bool squareLarson=false){n=r;V.clear();cache.clear();checks=0;for(int i=0;i<n;i++){vector<int>w;if(squareLarson){if(i%2==0)w=vector<int>(pool.begin(),pool.begin()+n);else w=vector<int>(pool.begin()+n,pool.end());}else w=choose(pool);assert(independent(w));V.insert(V.end(),w.begin(),w.end());}
    cout<<"CASE "<<name<<" field="<<field<<" rank="<<n<<" seed_state="<<seed<<" matrices=";for(int x:V)cout<<x<<",";cout<<"\n";S root;S p=mono();search(p,nullptr,lim,beam,&root);if(root.empty())return;
     for(int t=0;t<trials;t++){S start=perturb(mono(),50+10*t);cout<<"START "<<t<<"\n";print(start);search(start,&root,lim,beam,nullptr);}
     cout<<"TOTAL pair_splits="<<checks<<" cache="<<cache.size()<<"\n";}
    int main(){
     vector<int>fano={1,2,3,4,5,6,7,8,16};
     for(int f:{3,0}){field=f;run("Fano-plus-two-coloops",5,fano,3,60,10);}
     return 0;
    }

### phase2_structured_fields_exact.cpp

    #define main structured_route_main
    #include "phase2_structured_fields.cpp"
    #undef main
    void enumParts(M U,S P,map<S,int>&D){
     if(!U){sort(P.begin(),P.end());D.emplace(P,defect(P));return;}
     if(P.size()==3){if(info(U).valid){P.push_back(U);enumParts(0,P,D);}return;}
     auto a=bits(U);unsigned x=(1<<n)-1,lim=1u<<a.size();
     while(x<lim){if(x&1){M b=0;for(int j=0;j<(int)a.size();j++)if(x>>j&1)b|=M(1)<<a[j];if(info(b).valid){auto R=P;R.push_back(b);enumParts(U^b,R,D);}}
     unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;
     }
    }
    void exact(string name,vector<int> vec){
     n=4;V=vec;cache.clear();checks=0;
     map<S,int>D;enumParts((M(1)<<16)-1,{},D);
     S R;for(auto &[P,d]:D)if(d==0){R=P;break;}assert(!R.empty());
     map<S,int> dist{{R,0}};vector<vector<S>>buckets(13);buckets[0].push_back(R);int gap=0,aboveZero=0;long hist[13]={};
     for(int d=0;d<=12;d++){while(!buckets[d].empty()){S P=buckets[d].back();buckets[d].pop_back();if(dist[P]!=d)continue;
       int delta=d-D.at(P);gap=max(gap,delta);aboveZero+=(delta>0);hist[D.at(P)]++;
       if(delta>2){cout<<"OBSTRUCTION "<<name<<" max="<<d<<" own="<<D[P]<<"\n";print(P);exit(1);}
       neighbors(P,12,[&](const S&Q,int nd){assert(D.count(Q)&&D.at(Q)==nd);int ndist=max(d,nd);auto it=dist.find(Q);if(it==dist.end()||ndist<it->second){dist[Q]=ndist;buckets[ndist].push_back(Q);}});
     }}
     assert(dist.size()==D.size());cout<<"EXACT "<<name<<" field="<<field<<" total="<<D.size()<<" maxgap="<<gap<<" positivegap="<<aboveZero<<" pair_splits="<<checks<<" histogram=";for(long x:hist)cout<<x<<",";cout<<"\n";
    }
    int main(){
     for(int f:{3,0}){
      field=f;
      exact("determinant3-rainbow-lift",{14,1,2,4,13,1,2,8,11,1,4,8,7,2,4,8});
     }
     return 0;
    }

### phase2_structured_verify.py

    #!/usr/bin/env python3
    """Verify every printed route independently using integer XOR elimination."""
    import re,sys
    def good(b,V,n):
        piv={}
        for i in b:
            x=V[i]
            while x:
                j=x.bit_length()-1
                if j not in piv:
                    piv[j]=x; break
                x^=piv[j]
            else:return False
        return len(b)==n
    def read(s):
        return [tuple(sorted(map(int,re.findall(r'\d+',v)))) for v in re.findall(r'\[([^]]*)\]',s)]
    def d(P,n):
        return sum(n-len({i//n for i in b}) for b in P)
    def canonical(P):
        return tuple(sorted(P))
    f=sys.argv[1] if len(sys.argv)>1 else '/tmp/phase2_structured.log'
    family=None
    with open(f) as h:
        rows=list(h)
    i=0
    stats={}
    while i<len(rows):
        s=rows[i];i+=1
        if s.startswith('CASE '):
            family=s.split()[1]
            n=int(re.search(r'rank=(\d+)',s).group(1))
            V=list(map(int,re.search('matrices=(.*)',s).group(1).strip().strip(',').split(',')))
            assert len(V)==n*n and all(good(range(c*n,(c+1)*n),V,n) for c in range(n))
            root=None;stats[family]=[0,0,0]
        elif s.startswith('SUCCESS'):
            m=re.search(r'depth=(\d+) expanded=(\d+) all_pair_splits=(\d+) cap=(\d+)',s)
            length,expanded,splits,cap=map(int,m.groups());P=None
            assert cap>=2
            for j in range(length+1):
                row=rows[i];i+=1
                Q=read(row);assert len(Q)==n and sorted(sum(map(list,Q),[]))==list(range(n*n))
                assert all(good(b,V,n) for b in Q)
                assert int(re.search(r'D=(\d+)',row).group(1))==d(Q,n)<=cap
                if j==0:assert d(Q,n)+2==cap
                if P is not None:assert len(set(P)&set(Q))>=n-2
                P=Q
            assert d(P,n)==0
            if root is None:root=canonical(P)
            else: assert root==canonical(P)
            stats[family][0]+=1;stats[family][1]+=length;stats[family][2]+=splits
    print(stats)

### phase2_structured_fields_verify.py

    #!/usr/bin/env python3
    """Verify every printed route independently using integer XOR elimination."""
    import re,sys
    from itertools import permutations
    from functools import lru_cache
    @lru_cache(None)
    def det_terms(n):
        return [(q,(-1)**sum(q[i]>q[j] for i in range(n) for j in range(i+1,n))) for q in permutations(range(n))]
    def good(b,V,n):
        col=[V[i] for i in b]
        if len(col)!=n:return False
        d=sum(sign for q,sign in det_terms(n) if all((col[q[i]]>>i)&1 for i in range(n)))
        return d!=0 if field==0 else d%field!=0
    def read(s):
        return [tuple(sorted(map(int,re.findall(r'\d+',v)))) for v in re.findall(r'\[([^]]*)\]',s)]
    def d(P,n):
        return sum(n-len({i//n for i in b}) for b in P)
    def canonical(P):
        return tuple(sorted(P))
    f=sys.argv[1] if len(sys.argv)>1 else '/tmp/phase2_structured_fields.log'
    family=None
    with open(f) as h:
        rows=list(h)
    i=0
    stats={}
    while i<len(rows):
        s=rows[i];i+=1
        if s.startswith('CASE '):
            field=int(re.search(r'field=(\d+)',s).group(1));family=s.split()[1]+'-'+str(field)
            n=int(re.search(r'rank=(\d+)',s).group(1))
            V=list(map(int,re.search('matrices=(.*)',s).group(1).strip().strip(',').split(',')))
            assert len(V)==n*n and all(good(range(c*n,(c+1)*n),V,n) for c in range(n))
            root=None;stats[family]=[0,0,0]
        elif s.startswith('SUCCESS'):
            m=re.search(r'depth=(\d+) expanded=(\d+) all_pair_splits=(\d+) cap=(\d+)',s)
            length,expanded,splits,cap=map(int,m.groups());P=None
            assert cap>=2
            for j in range(length+1):
                row=rows[i];i+=1
                Q=read(row);assert len(Q)==n and sorted(sum(map(list,Q),[]))==list(range(n*n))
                assert all(good(b,V,n) for b in Q)
                assert int(re.search(r'D=(\d+)',row).group(1))==d(Q,n)<=cap
                if j==0:assert d(Q,n)+2==cap
                if P is not None:assert len(set(P)&set(Q))>=n-2
                P=Q
            assert d(P,n)==0
            if root is None:root=canonical(P)
            else: assert root==canonical(P)
            stats[family][0]+=1;stats[family][1]+=length;stats[family][2]+=splits
    print(stats)

### latin5rain-screen.py

    import itertools,collections,time
    n=5
    P=list(itertools.permutations(range(n)))
    id=tuple(range(n))
    L=[]
    def extend(cols, used):
     if len(cols)==n:
      L.append(tuple(cols));return
     for p in P:
      if all(p[i] not in used[i] for i in range(n)):
       extend(cols+[p],[u|{p[i]} for i,u in enumerate(used)])
    extend([id],[{i} for i in range(n)])
    print('normalized rank5 rainbows',len(L))
    S=set(L)
    def defect(t):return sum(n-len({p[i] for p in t}) for i in range(n))
    def neighbors(t):
     for a,b in itertools.combinations(range(n),2):
      ts=[p[:a]+(p[b],)+p[a+1:b]+(p[a],)+p[b+1:] for p in t]
      for mask in range(2,1<<n,2):
       yield tuple(ts[j] if mask>>j&1 else t[j] for j in range(n))
    cs=[]
    unseen=set(S)
    while unseen:
     t=unseen.pop();Q=[t]
     for u in Q:
      for q in neighbors(u):
       if q in unseen:
        unseen.remove(q);Q.append(q)
     cs.append(len(Q))
    print('rank5 normalized D0 components',len(cs),collections.Counter(cs))
    # Important: row-first normalization maps all-directions swaps preserving defect;
    # moves touching first direction may create additional quotient edges via row relabeling.
    def normalized_neighbors(t):
     # first direction swap followed by global row swap is equivalent to swapping complement
     # (fixed-first-direction graph thus covers all normalized quotient edges).
     yield from neighbors(t)
    # D<=2 component BFS may contain massive but finite; stop after all rainbows reached.
    start=min(S); seen={start};Q=[start];nR=1
    for t in Q:
     for q in neighbors(t):
      if q not in seen and defect(q)<=2:
       seen.add(q);Q.append(q)
       if q in S:nR+=1
     if nR==len(S):break
    print('D<=2 explored',len(seen),'rainbows seen',nR)

### Replay commands

    cd /tmp
    python3 latin4screen2.py
    python3 latin56probe.py
    python3 latin5rain-screen.py
    python3 phase2_signed_jm.py
    python3 phase2_rank3trap.py
    for name in phase2_structured phase2_structured_exact phase2_structured_k33 phase2_structured_k5gaps phase2_structured_fields phase2_structured_fields_exact; do
      g++ -O3 -std=c++17 "$name.cpp" -o "$name"
      "./$name" > "$name.log"
    done
    python3 phase2_structured_verify.py phase2_structured.log
    python3 phase2_structured_fields_verify.py phase2_structured_fields.log

Read the EXACT and TOTAL records for the complete and beam graph scans.
All these results are distinguished from the universal kernel results.
