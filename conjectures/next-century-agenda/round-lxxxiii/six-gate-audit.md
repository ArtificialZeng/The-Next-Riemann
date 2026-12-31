# Round LXXXIII — Six-gate audit and reproducible adversarial crucible

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Outcome C, provisional Phase 2 pass.** The frozen existential assertion survives the tests; it is not a proved universal theorem.

| Gate | Status and evidence |
|---|---|
| 1: falsification | Provisional pass: all-cover enumeration on 14 tractable graphs, hard-graph and multi-cut witnesses, both 60-vertex PCC counterexamples, additional published 68/112-vertex examples; no graph-wide failure. |
| 2: native formulation | Pass: unchanged Phase One carrier; actual capped cubic graph, linear submodule and signed currents, no proxy. |
| 3: nontrivial structure | Pass: the entire odd Flower family, exact active threshold three, simple connectedness and bridgelessness, with uniform structural proof. |
| 4: two-pillar reach | Pass conditional: both frozen projections unchanged; exact gluing under joint compatibility. No claim of independence. |
| 5: anti-collapse | Provisional pass: actual J7 fixed-cover threshold four, Petersen joint-boundary obstruction, genuine proper-hyperplane union. No reverse implication or universal priority guarantee. |
| 6: kernel audit | See verification.txt and PR replay; all named theorems in the permitted dependency whitelist. |

The precise computational domain, finite recursion, witnesses and transcripts are appended below. Normalized signatures are quotient classes under matching-row relabelings preserving fixed port order and common nonzero field scaling. A single cut marginal, even when attainable, is not sufficient to guarantee compatibility with a second cut; the native Petersen countermodel proves this obstruction separately.
## Axis 2 — Exact all-cover falsification and the cut-signature gauntlet

**Quantifiers.** Throughout this dossier the tested candidate is existence of a Berge–Fulkerson multiset of six perfect matchings and of at most three complementary layer currents over `ZMod 5` with nowhere-zero sum. Repeated matching copies are allowed, and a chosen current may vanish on individual cycle components. We do **not** strengthen the axiom to arbitrary covers, mandatory support on each component, or a fixed one-coefficient orientation rule. Our finite computation establishes no universal conjecture and no logical independence.

## 1. Complete unordered-multiset enumeration

Order edges lexicographically by their endpoints. Generate every perfect matching by choosing an unmatched vertex with the fewest available neighbors, then branching on each possible mate. No positive or negative decision relies on random draws. To enumerate six-matching covers, record the edges currently covered zero, once, or twice, and the still-admissible perfect matchings (none may hit a saturated edge). Select a deterministic unsaturated edge minimizing the number of candidate ways to fill its remaining one or two incidences. If the remaining incidence is one, choose any admissible matching containing it; if two, choose an unordered pair with replacement of such matchings. Reject any pair that oversaturates another edge. Recurse. A final cover, viewed as an unordered multiset, uniquely determines the exact remaining multiset of matching copies through the selected pivot edge. Inductively each final cover occurs exactly once, and every feasible cover has a branch. At five selected copies, the once-covered mask must be exactly the remaining matching and every edge must already have positive count; at four copies with all edges positive the remaining two matchings partition the once-covered edges, with one chosen deterministic edge selecting the first matching. These are exact tail shortcuts. Duplicate exclusion and a separate direct edge-capacity check are also implemented.

For a matching complement, each cycle carries one freely chosen coefficient in F5; choose a deterministic orientation by starting at its least vertex. The selected three matching copies supply a finite system of signed linear disequalities: each edge receives the signed sum of its incident cycle coefficients, and that sum must not vanish. The exhaustive bit-domain DFS stores a 5-bit set of allowed residues per cycle. A row with no unassigned variables is checked directly; a row with one unassigned variable excludes exactly the one residue balancing its signed sum; all other rows wait. This propagation never deletes a feasible solution. Branching exhausts all remaining values. Every positive answer is independently checked by reconstructing the flow on every oriented edge and checking each vertex balance. A normalized signed row may be deduplicated without changing its constraint. Triple answers are cached by the exact multiset of the three selected matching masks: unused matching copies contribute zero and cannot affect the current feasibility. Every labeled triple of slots in each unordered six-cover remains counted (including repeated matching slots). For all 14 graphs the full histogram is computed; there is no cap or timeout on this enumeration. The slower reference solver from Round LXXXII independently matched the full histograms for all previous cases, including the 13,776 Flower J7 covers and 7,484 DoubleStar covers.

| Graph | Perfect matchings | Unordered BF multisets | Covers with no successful triple |
|---|---:|---:|---:|
| K4 | 3 | 1 | 0 |
| Petersen | 6 | 1 | 0 |
| Blanuša #2 | 19 | 22 | 0 |
| Blanuša #1 | 20 | 24 | 0 |
| Flower J5 | 32 | 132 | 0 |
| Loupekine #1 | 36 | 161 | 0 |
| Loupekine #2 | 36 | 161 | 0 |
| Celmins–Swart #1 | 56 | 466 | 0 |
| Celmins–Swart #2 | 59 | 500 | 0 |
| Flower J7 | 128 | 13,776 | **126** |
| DoubleStar (30 vertices) | 124 | 7,484 | **324** |
| Petersen dot Blanuša #1 | 58 | 480 | 0 |
| Petersen dot Blanuša #2 | 58 | 556 | 0 |
| Petersen vertex 3-sum Petersen | 16 | 8 | 0 |
| **Total** | | **23,772** | **450** |

All 14 individual graphs have a feasible cover, but the new bad-cover records are sharply nonvacuous. Flower J7's first bad cover has perfect-matching mask indices `(14,23,47,70,95,125)`; DoubleStar's first is `(0,15,67,71,110,120)`. Every triple is UNSAT for these particular covers. Neither record refutes the frozen existential axiom. The count of 475,440 decisions means 20 labeled triples per cover; it is not a count of distinct graphs or independent mathematical theorems. The exact full histograms and independently checkable witness coefficients are reproduced below.

## 2. Hard named graphs and primary-source identity

The Round LXXXII graph arrays and verified source identities are reused byte-for-byte from its frozen dossier (SHA256 verified by replay). DoubleStar, Goldberg5 and Watkins edge lists are quoted as numerical endpoint data from [Forbes, Grannell and Griggs, *Snark designs*, §§9,12,13](https://arxiv.org/pdf/1207.3032). Goldberg7 uses the 8-vertex cyclic block construction in [Graph Theory, 2024, DOI 10.1007/s00373-024-02844-y](https://doi.org/10.1007/s00373-024-02844-y). The order-44 oddness-four graph is the first exact adjacency list of [Goedgebeur et al., arXiv:1901.10911, Appendix 2](https://arxiv.org/pdf/1901.10911). For the large published no-Petersen-coloring examples, numerical endpoint data are retained from the author's [CAOS archive at commit 96511619090f6f7cebb4fea9c44d4b188889866f](https://github.com/fsantibanezleal/CAOS_RESEARCH/tree/96511619090f6f7cebb4fea9c44d4b188889866f/problems/combinatorics/petersen-coloring/data) (the script includes original file hashes). These are the exact source graphs; no inference about generic graphs is based on isomorphism labels alone. The replay checks simplicity, cubicity, connectivity, absence of bridges by deletion of every edge, and girth for each graph.

| Hard named example | Vertices | Exact matching count | First feasible cover index in deterministic enumeration |
|---|---:|---:|---:|
| Flower J9 | 36 | 512 | 1 |
| DoubleStar | 30 | 124 | 1 |
| Goldberg5 | 40 | 584 | 1 |
| Goldberg7 | 56 | 6,500 | 1 |
| Watkins | 50 | 1,286 | 1 |
| Oddness-four example | 44 | 560 | 1 |
| G52a, G52b | 52 each | 1,662 each | 1 each |
| Szekeres | 50 | 1,216 | 5 |
| G60a, G60b | 60 each | 4,665 each | 1 each |

For the 68- and 112-vertex examples it is unnecessary to enumerate every perfect matching once an explicit positive cover/current is available. The 68-vertex source BF cover has exactly two successful triples. The two order-112 source BF covers have **zero** successful triples, a real quantifier trap. Starting with those source covers, an alternating-cycle walk over BF covers (seed 83) found a positive cover after 45 different unordered covers for the main order-112 graph and after 156 for the d3 variant. The walk is not exhaustive and the counts are discovery metadata, not proof of lack of earlier witnesses in all other orders. The successful edge-index matching multisets and exact cycle coefficients, plus both original failing source covers, are embedded in the replay: these certificates do not depend on rerunning the walk, MILP, internet access, or random seeds. To reproduce the discovery procedure, choose two matching slots uniformly, find disjoint even cycles in their symmetric difference, independently flip membership on every cycle with probability 1/2, then inspect newly seen unordered multisets by all twenty exact triple tests. Such flips preserve perfect matching status and edge multiplicities. The replay validates the resulting certificates directly.

### The order-60 source boundary check

On the exact source construction of [Goedgebeur et al., arXiv:2608.10028v4, §4 Figure 9](https://arxiv.org/pdf/2608.10028v4), replace the first four-pole W in either G52 by two W's. With `(i1,i2,o1,o2)` the old ordered ports, join the first o1 to second i2, first o2 to second i1; keep the first two input ports and reverse the second pair of output ports. Each replacement adds eight vertices. If R is the set of admitted ordered four-pole Petersen edge-color tuples then the doubled replacement has relation

\[
R' = \{(a,b,h,g):(a,b,c,d)\in R, (e,f,g,h)\in R,\ c=f,\ d=e\}.
\]

The exact relation calculation gives R'=R (315 ordered tuples). An independent direct 16-vertex multipole search agrees, with 3,796 exact DFS nodes and 1,560 full assignments. The original five-pole F and the final cyclic boundary test are unchanged; both G60 constructions have no Petersen coloring by this finite transfer. Thus the positive three-current witnesses on these graphs are on genuine, source-derived larger obstructions, rather than merely order-matched random cubic graphs. The 68- and 112-vertex graphs are archive-source identities; their Petersen-coloring status is taken from those primary sources, not newly independently refuted by our current solver.

## 3. Cut gluing: exact interface theorem

Let cubic graphs be cut into multipoles, keeping one port at each severed endpoint with its edge membership and an outward current value for each of six labels. A local realization uses one incident edge/port per matching per vertex, multiplicity two on every internal edge and port, zero current for a label on its matching edges, zero divergence at each vertex, nowhere-zero sum on every edge/port, and an active set of at most three globally designated labels. If and only if the two sides have such realizations with matching membership equal label-by-label on corresponding ports and **opposite outward layer currents** label-by-label, they glue to a global realization: identify matched endpoints into a new edge; the matching constraints continue to hold at each endpoint; choose one fixed orientation for the glued edge and use the opposite outward values on its two sides; then support, divergence, and nonzero sum are inherited. Conversely, restrict a global witness to the cut multipoles to get these data. The active set must be shared: it is not enough that each multipole has its own unrelated three labels.

For a three-edge cut, the number of vertices on each side is odd since \(3|V(S)|=2|E(S)|+3\). Each perfect matching therefore uses an odd number of the three cut edges. A six-cover has exactly six matching incidences across the cut, so each of its six copies uses exactly one edge; the matching labels partition into three disjoint pairs, according to their omitted edge for the complementary current. Each layer row is a permutation of \((0,a,-a)\) since cut balance is zero. The three chosen labels have multiplicity pattern \((1,1,1)\) or a permutation of \((2,1,0)\). Three labels all on the same omitted port are impossible, and any valid total sum has nonzero values on every port. Boundary currents may be zero even if that layer is active elsewhere.

Fix the order of the three ports. Canonicalize by a common nonzero scalar in F5 and by permutations inside each omitted-edge pair. There are exactly **69** possible signatures:

* Type (1,1,1): the total is a rank-two linear map of three scalars (kernel of size five) into the plane of zero-sum port vectors. There are \(4\cdot3=12\) nowhere-zero port vectors. Thus \(60\) scalar triples, or \(15\) after common scaling.
* Type (2,1,0): six choices of the doubled and singleton omission. Normalize the singleton coefficient to one; the sum of the two duplicated coefficients has three allowed nonzero values (the excluded value makes the third port vanish). For each fixed allowed sum, there are three unordered coefficient pairs in F5 (one equal pair and two unequal pairs). This gives \(6\cdot3\cdot3=54\).

For a vertex 3-sum, reconstructing the deleted vertex on each side from a global witness gives a valid full-graph witness: each matching has exactly one crossing, and each current has zero net outward flux at the inserted vertex. Conversely, a common signature in the closed graphs at the two deleted vertices (after the specified port bijection) gives exactly the gluing criterion above. The common scale absorbs the sign change, and label permutations inside each two-label omission class align all three active labels and the inactive ones.

The exact all-solution vertex-0 signature computation (the port order is the incident edge order) gives:

| Graph | Union of signatures over covers | Type (1,1,1) | Type (2,1,0) | First ten covers' intersection |
|---|---:|---:|---:|---:|
| Petersen (only one cover) | 63 | 15 | 48 | 63 |
| Blanuša #2 | 65 | 15 | 50 | 18 |
| Blanuša #1 | 65 | 15 | 50 | 7 |
| Flower J5 | 69 | 15 | 54 | 1 |

The four unions have common intersection of size 63. Flower J5 reaches every mathematically possible class by the 91st cover, so the remaining covers cannot enlarge the union. In each test, selected label triples and each of the five possible coefficients of their three boundary cycle variables are enumerated, and the remaining coefficients are decided by the exact finite solver. Fixed-cover intersections shrink; they are not independent for multiple cut locations.

**Explicit multicut incompatibility on Petersen.** Use its unique six-matching multiset ordered by increasing perfect-matching bit mask, and designate labels 0,1,2. The cuts at vertices 0 and 2 are edge-disjoint. All \(5^6\) possible selected cycle-coefficient assignments give exactly 240 successful assignments. The two cuts have 48 distinct labeled boundary arrays each, but the joint set has 200, not \(48^2=2304\). In particular the separately feasible arrays

\[
a=((0,0,0),(0,1,4),(1,0,4)),\qquad
b=((0,0,0),(1,0,4),(0,1,4))
\]

at the first and second cut cannot occur together for that fixed cover and designated triple. The separately valid witnesses are `[0,2,1,4,1,3,0,0,0,0,0,0]` and `[0,4,4,4,3,1,0,0,0,0,0,0]`. The full Cartesian product would therefore be an invalid compositional relaxation. This is a fixed-interface obstruction, not universal impossibility for some glued graph after allowing all covers and currents.

A two-edge cut has even side size; each perfect matching uses either zero or two cut edges. Exactly two of the six copies use both cut edges, with the other four copies using neither. A four-edge cut has even side size and each matching can cross zero, two, or four times. For four-edge cuts we use the complete per-label port state rather than an assumed reduction to the three-edge pattern. To attack the global axiom rather than just independent gluing compatibility, 16 deterministic nontrivial cut-sum graphs were constructed and exact matching/current witnesses found: 2-sums and 3-sums of Petersen/Blanuša and longer chains, iterated four-pole dot products, and all three cut sizes for Petersen joined to each of Szekeres and the two G52 graphs. The results and exact port recipes appear in the replay and output; no failing graph-level instance was found.

## 4. Exact replay

Extract the following Python block and run it from this directory (or pass the immutable Round LXXXII dossier's path as the single argument). It uses the standard library, checks the locked prior source SHA, enumerates all 14 histograms, verifies each finite witness and exact failed prefix where applicable, validates the G60 boundary theorem and all three source-archive records, and reconstructs the cut-signature and multicut obstructions. The computation is finite calibration, not an unconditional universal theorem.

```python
#!/usr/bin/env python3
# Replay requires ONLY Python stdlib and the immutable previous round dossier.
# Run with optional argument: path to round-lxxxii/six-gate-audit.md.
from pathlib import Path
import hashlib,sys,itertools,collections
prior=Path(sys.argv[1]) if len(sys.argv)>1 else Path("../round-lxxxii/six-gate-audit.md")
raw=prior.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="29ed2ac8e77c7202cf26082ba6e17309c54111218fe8d92a8c626330d98f1e76"
scope={"__name__":"frozen_round_lxxxii"}
exec(compile(raw.decode().split("```python\n")[1].split("```")[0],str(prior),"exec"),scope)
globals().update({k:v for k,v in scope.items() if not k.startswith("__")})

import sys,time,itertools,collections
def pm_list(E):
 n=max(max(e) for e in E)+1; A=[[] for _ in range(n)]
 for i,(u,v) in enumerate(E):A[u].append((v,i));A[v].append((u,i))
 out=[]
 def rec(U,M):
  if not U:out.append(M);return
  js=[i for i in range(n) if U>>i&1]
  u=min(js,key=lambda u:sum(bool(U>>v&1) for v,e in A[u]))
  for v,e in A[u]:
   if U>>v&1:rec(U^(1<<u)^(1<<v),M|(1<<e))
 rec((1<<n)-1,0)
 return sorted(out)

def indices(mask):
 while mask:
  x=mask&-mask;yield x.bit_length()-1;mask^=x

def covers(E,P):
 m=len(E); full=(1<<m)-1; N=len(P)
 inv=[sum(1<<j for j,x in enumerate(P) if x>>e&1) for e in range(m)]
 allp=(1<<N)-1
 stats=collections.Counter()
 def rec(ones,twos,avail,C):
  stats['nodes']+=1
  if twos==full:
   assert not ones and len(C)==6
   stats['covers']+=1
   yield tuple(sorted(C));return
  if len(C)>=6:return
  if len(C)==5:
   # remaining capacities must all 0 or 1, exactly one PM.
   if ones|twos!=full:return
   if ones in PI:
    j=PI[ones];stats['covers']+=1
    yield tuple(sorted(C+(j,)))
   return
  if len(C)==4 and (ones|twos)==full:
   # all remaining edges need 1 more, split them into two disjoint PMs
   # pick one deterministic edge, unique side for the first P.
   e=next(indices(ones))
   for i in indices(avail&inv[e]):
    x=P[i]
    if ones^x in PI:
     stats['covers']+=1
     yield tuple(sorted(C+(i,PI[ones^x])))
   return
  # select the deficit edge with the fewest feasible choices, independent of final cover labels.
  missing=full^twos
  def key(e):
   k=(avail&inv[e]).bit_count()
   return (k if ones>>e&1 else k*(k+1)//2,e)
  e=min(indices(missing),key=key)
  cand=list(indices(avail&inv[e]))
  if ones>>e&1:
   choices=((i,) for i in cand)
  else:
   choices=itertools.combinations_with_replacement(cand,2)
  for I in choices:
   a,b,c=ones,twos,avail
   ok=True
   for i in I:
    x=P[i]
    if x&b:ok=False;break
    new=x&a; b|=new;a^=x
    for f in indices(new):c&=~inv[f]
   if ok:yield from rec(a,b,c,C+I)
 PI={x:j for j,x in enumerate(P)}
 return rec(0,0,allp,()),stats


def from_one(E):return norm((a-1,b-1) for a,b in E)
DoubleStar=from_one([(13,16),(15,16),(12,15),(16,19),(15,18),(23,25),(25,29),(28,29),(25,26),(29,30),(21,24),(21,22),(22,27),(17,21),(20,22),(10,14),(9,10),(9,11),(7,10),(4,9),(5,6),(2,6),(1,2),(6,8),(2,3),(14,19),(7,13),(5,26),(8,23),(13,17),(19,24),(7,23),(14,26),(8,24),(5,17),(1,18),(12,30),(20,28),(4,27),(3,11),(18,28),(27,30),(11,20),(1,4),(3,12)])
Goldberg5=from_one([(15,16),(14,15),(15,21),(21,26),(25,26),(26,27),(16,27),(14,25),(7,10),(2,6),(6,10),(4,6),(3,4),(3,7),(1,3),(1,2),(9,17),(5,8),(8,9),(8,11),(11,13),(13,17),(12,13),(5,12),(24,32),(28,29),(24,28),(28,30),(30,33),(32,33),(33,36),(29,36),(31,34),(38,40),(34,38),(37,38),(35,37),(31,35),(35,39),(39,40),(2,16),(7,25),(10,17),(1,5),(9,32),(12,29),(24,31),(36,40),(14,34),(27,39),(20,21),(4,18),(11,19),(22,30),(23,37),(19,22),(22,23),(20,23),(18,20),(18,19)])
Watkins=from_one([(1,2),(1,4),(1,15),(2,3),(2,8),(3,6),(3,37),(4,6),(4,7),(5,10),(5,11),(5,22),(6,9),(7,8),(7,12),(8,9),(9,14),(10,13),(10,17),(11,16),(11,18),(12,14),(12,33),(13,15),(13,16),(14,20),(15,21),(16,19),(17,18),(17,19),(18,30),(19,21),(20,24),(20,26),(21,50),(22,23),(22,27),(23,24),(23,25),(24,29),(25,26),(25,28),(26,31),(27,28),(27,48),(28,29),(29,31),(30,32),(30,36),(31,36),(32,34),(32,35),(33,34),(33,40),(34,41),(35,38),(35,40),(36,38),(37,39),(37,42),(38,41),(39,44),(39,46),(40,46),(41,46),(42,43),(42,45),(43,44),(43,49),(44,47),(45,47),(45,48),(47,50),(48,49),(49,50)])
odd4rows=[(12,14,27),(6,9,16),(4,9,17),(5,7,39),(2,5,13),(3,4,16),(1,7,15),(3,6,17),(11,12,15),(1,2,35),(11,13,14),(8,10,34),(0,8,13),(4,10,12),(0,10,15),(6,8,14),(1,5,17),(2,7,16),(22,26,29),(31,36,38),(25,27,42),(23,25,43),(18,23,42),(21,22,40),(25,32,33),(20,21,24),(18,27,43),(0,20,26),(29,32,34),(18,28,30),(29,31,33),(19,30,32),(24,28,31),(24,30,34),(11,28,33),(9,37,38),(19,37,39),(35,36,40),(19,35,41),(3,36,41),(23,37,41),(38,39,40),(20,22,43),(21,26,42)]
Odd4=norm((a,b) for a,row in enumerate(odd4rows) for b in row if a<b)
def goldberg(n):
 E=[(8*i+a-1,8*i+b-1) for i in range(n) for a,b in [(1,2),(1,7),(2,8),(3,4),(3,8),(4,7),(5,6),(6,7),(6,8)]]
 E +=[(8*i+a-1,8*((i+1)%n)+b-1) for i in range(n) for a,b in [(2,1),(4,3),(5,5)]]
 return norm(E)
def hard(name,E,L=50):
 print('HARD',name,graphcheck(E),flush=True)
 P=pm_list(E);print('PM',len(P),flush=True)
 it,stats=covers(E,P);fail=0
 for k,C in enumerate(it,1):
  CC=[list(indices(P[j])) for j in C];verify_matching_cover(E,CC)
  cyc,grp,cv=cycle_vectors(E,CC)
  for t in combinations(range(6),3):
   x,n,s=solve_flow(E,cyc,grp,active=t)
   assert s!='capped'
   if x is not None:
    print('WITNESS',name,'cover_index',k,'PM_indices',C,'triple',t,'coefficients',x,'flow',verify_flow(E,cyc,grp,x,False),flush=True);return (len(P),k,tuple(C),t,x)
  fail+=1
  if k==L:print('PREFIX',name,'failed covers',fail,'NOT_EXHAUSTIVE',flush=True);return
 print('EXHAUST',name,stats,'failed covers',fail,flush=True)
G={'DoubleStar':DoubleStar,'Goldberg5':Goldberg5,'Goldberg7':goldberg(7),'Watkins':Watkins,'Odd4':Odd4}
G.update({x:norm(DATA[x]['edges']) for x in ['G52a','G52b','SzekeresInitial']})

HARD_GRAPHS=dict(G); HARD_GRAPHS['flower9']=flower(9)

def sum3(A,B,v=0,w=0,perm=(0,1,2)):
 a=sorted(next(x for x in e if x!=v) for e in A if v in e);b=sorted(next(x for x in e if x!=w) for e in B if w in e)
 na=max(max(e) for e in A)+1;nb=max(max(e) for e in B)+1
 am={x:i for i,x in enumerate(y for y in range(na) if y!=v)}
 bm={x:na-1+i for i,x in enumerate(y for y in range(nb) if y!=w)}
 return norm([(am[x],am[y]) for x,y in A if v not in (x,y)]+[(bm[x],bm[y]) for x,y in B if w not in (x,y)]+[(am[a[i]],bm[b[perm[i]]]) for i in range(3)])
def sum2(A,B,e=0,f=0,sw=False):
 na=max(max(x) for x in A)+1;a=A[e];b=B[f]
 E=[x for j,x in enumerate(A) if j!=e]+[(u+na,v+na) for j,(u,v) in enumerate(B) if j!=f]
 return norm(E+[(a[i],b[i^sw]+na) for i in range(2)])
def sum4(Q,e1,e2,perm=(0,1,2,3)):
 a,b=Q[e1];c,d=Q[e2]; assert len({a,b,c,d})==4
 E=list(WE)+[(a+8,b+8) for j,(a,b) in enumerate(Q) if j not in (e1,e2)]
 T=[a,b,c,d];E += [(WP[i],T[perm[i]]+8) for i in range(4)]
 return norm(E)
def G60(switch):
 E=G52(switch); i1,i2,o1,o2=WP
 T={i1:i1,i2:i2,o1:o2+52,o2:o1+52}
 Q=[]
 for a,b in E:
  if a<8 and b<8:Q.append((a,b))
  elif a<8:Q.append((T[a],b))
  else:Q.append((a,b))
 Q += [(a+52,b+52) for a,b in WE]+[(o1,i2+52),(o2,i1+52)]
 return norm(Q)
P=norm(DATA['Petersen']['edges']);B1=norm(DATA['dot3']['edges']);B2=norm(DATA['dot2']['edges']);F5=norm(DATA['flower5']['edges'])
G={'3sum-P10-P10':sum3(P,P),'3sum-B1-B2':sum3(B1,B2,3,7,(2,0,1)),'3sum-chain':sum3(sum3(P,B1),F5,8,12,(1,0,2)),'2sum-P10-B1':sum2(P,B1),'2sum-chain':sum2(sum2(P,B1),F5,3,7,True),'4sum-P10dotP10dotB1':sum4(norm(DATA['P10dotBlanusa1']['edges']),0,5),'4sum-P10dotP10dotB2':sum4(norm(DATA['P10dotBlanusa2']['edges']),0,5,(0,2,1,3)),'G60a':G60(True),'G60b':G60(False)}

GLUE_GRAPHS=dict(G)
for name in ['SzekeresInitial','G52a','G52b']:
 Q=norm(DATA[name]['edges'])
 GLUE_GRAPHS.update({'2sum-P10-'+name:sum2(P,Q),'3sum-P10-'+name:sum3(P,Q,0,0,(1,2,0)),'4sum-P10-'+name:sum4(Q,0,5)})

def pm_rows(E,M):
 n=max(max(e) for e in E)+1;adj=[[] for _ in range(n)]
 R=[None]*len(E)
 for i,(a,b) in enumerate(E):
  if not (M>>i&1):adj[a].append((b,i));adj[b].append((a,i))
 seen=set();k=0
 for a in range(n):
  if a in seen:continue
  v=a;p=-1
  while v not in seen:
   seen.add(v);w,i=next((w,i) for w,i in adj[v] if w!=p)
   R[i]=(k,1 if v<w else -1);p,v=v,w
  assert v==a;k+=1
 return R,k
def fastsolve(rows,k):
 # deduplicate rows up to global sign; each row is subset of variables, signed coefficients ±1
 if any(not r for r in rows):return None,0
 rows=list({tuple((j,s*r[0][1]) for j,s in r) for r in rows})
 cols=[[] for _ in range(k)]
 for i,r in enumerate(rows):
  for j,s in r:cols[j].append(i)
 deg=[len(c) for c in cols];nodes=0
 val={1:0,2:1,4:2,8:3,16:4}
 def dfs(D,Q):
  nonlocal nodes
  nodes+=1
  while Q:
   i=Q.pop();r=rows[i];u=-1;b=0;more=False
   for j,s in r:
    d=D[j]
    if d in val:b+=s*val[d]
    elif u<0:u=j;sg=s
    else:more=True;break
   if more:continue
   if u<0:
    if b%5==0:return None
   else:
    bad=1<<((-b*sg)%5);d=D[u]
    if d&bad:
     nd=d^bad
     if not nd:return None
     D[u]=nd
     if nd in val:Q.extend(cols[u])
  I=[j for j,d in enumerate(D) if d not in val]
  if not I:return [val[d] for d in D]
  j=min(I,key=lambda j:(D[j].bit_count(),-deg[j],j))
  for z in indices(D[j]):
   D2=D.copy();D2[j]=1<<z;ans=dfs(D2,list(cols[j]))
   if ans is not None:return ans
  return None
 x=dfs([31]*k,list(range(len(rows))))
 return x,nodes
def test_triple(E,R,C):
 # preserve repeated copies for independent verification though aggregate also valid
 rows=[[] for _ in E];k=0
 for i in C:
  r,a=R[i]
  for j,z in enumerate(r):
   if z is not None:rows[j].append((z[0]+k,z[1]))
  k+=a
 x,n=fastsolve(rows,k)
 if x is not None:
  f=[sum(x[j]*s for j,s in r)%5 for r in rows];assert all(f)
  bal=[0]*(max(max(e) for e in E)+1)
  for (a,b),z in zip(E,f):bal[a]+=z;bal[b]-=z
  assert all(z%5==0 for z in bal)
 return x,n
def fastall(name,E):
 ts=time.time();P=pm_list(E);R=[pm_rows(E,M) for M in P];it,stats=covers(E,P);seen=set();H=Counter();nodes=0;cache={};firstgood=None;firstbad=None
 print('STARTFAST',name,'PM',len(P),flush=True)
 for C in it:
  assert C not in seen;seen.add(C);sat=0
  # direct capacity check independent of enumeration bookkeeping
  assert Counter(e for j in C for e in indices(P[j]))==Counter({e:2 for e in range(len(E))})
  for t in combinations(range(6),3):
   key=tuple(C[i] for i in t)
   if key not in cache:
    x,k=test_triple(E,R,key);nodes+=k
    cache[key]=x is not None
    if x is not None and firstgood is None:firstgood=(C,t,x)
   sat+=cache[key]
  H[sat]+=1
  if sat==0 and firstbad is None:firstbad=C

 print('DONEFAST',name,'PM',len(P),'covers',len(seen),'nodes',dict(stats),'triple_histogram',dict(sorted(H.items())),'distinct_triples',len(cache),'flowNodes',nodes,'firstgood',firstgood,'firstbad',firstbad,flush=True)

 return (len(P),len(seen),dict(sorted(H.items())),len(cache),nodes)

def constrained_flow(E,cycles,groups,active,fixed,max_nodes=1000000):
    common=False;full=False
    k=len(cycles);m=len(E);rows=[[(j,cycles[j][e]) for j in range(k) if cycles[j][e]] for e in range(m)]
    assert all(len(row)==4 for row in rows)
    cols=[[e for e,row in enumerate(rows) if any(j==i for j,s in row)] for i in range(k)]
    grp=[[i for i,g in enumerate(groups) if g==j] for j in range(6)]
    mag=[0,1,2,2,1];nodes=0
    # Random search first for witness, reproducible. Exact verification below.
    rng=random.Random(82+len(E)+common)
    for _ in range(0):
        if common:
            a=[rng.randrange(3) for i in range(6)]
            x=[(a[g]*rng.choice([-1,1]))%5 for g in groups]
        else:x=[rng.randrange(5) for i in range(k)]
        if active is not None:x=[v if groups[j] in active else 0 for j,v in enumerate(x)]
        if all(sum(x[j]*s for j,s in r)%5 for r in rows):return x,0,'random certificate'
    def prop(D):
        while True:
            change=False
            if common:
                for js in grp:
                    intersection=set.intersection(*[{mag[x] for x in D[j]} for j in js])
                    if not intersection:return False
                    for j in js:
                        nd={x for x in D[j] if mag[x] in intersection}
                        if nd!=D[j]:D[j]=nd;change=True
            for row in rows:
                unknown=[(j,s) for j,s in row if len(D[j])>1]
                if len(unknown)==0:
                    if sum(next(iter(D[j]))*s for j,s in row)%5==0:return False
                elif len(unknown)==1:
                    j,s=unknown[0];z=(-sum(next(iter(D[i]))*t for i,t in row if i!=j)*pow(s%5,-1,5))%5
                    if z in D[j]:
                        D[j].remove(z);change=True
                        if not D[j]:return False
            if not change:return True
    capped=False
    def dfs(D):
        nonlocal nodes,capped
        nodes+=1
        if nodes>max_nodes:capped=True;return None
        if not prop(D):return None
        J=[j for j,d in enumerate(D) if len(d)>1]
        if not J:return [next(iter(d)) for d in D]
        j=min(J,key=lambda j:(len(D[j]),-len(cols[j]),j))
        for v in sorted(D[j]):
            D2=[set(d) for d in D];D2[j]={v};x=dfs(D2)
            if x is not None:return x
            if capped:return None
        return None
    # Global nonzero scaling symmetry normalize first nonzero coordinate if desired;
    # here we leave all 5 values so exhaustive certificate has no hidden symmetry.
    x=dfs([{fixed[i]} if i in fixed else (set(range(5)) if groups[i] in active else {0}) for i in range(k)])
    return x,nodes,'capped' if capped else ('exhaustive witness' if x is not None else 'exhaustive UNSAT')
def canonical(omit,vals):
 return min(tuple(tuple(sorted(v*s%5 for o,v in zip(omit,vals) if o==p)) for p in range(3)) for s in range(1,5))
# outgoing row on all three ports for omitted edge p: coefficient on first present edge, minus on second.
def outgoing(p,v):
 a,b=[i for i in range(3) if i!=p];t=[0]*3;t[a]=v;t[b]=-v;return t
def sig_valid(omit,x):
 return all(sum(outgoing(p,v)[i] for p,v in zip(omit,x))%5 for i in range(3))
def universe():
 return {canonical(omit,x) for omit in itertools.combinations_with_replacement(range(3),3) if len(set(omit))>=2 for x in itertools.product(range(5),repeat=3) if sig_valid(omit,x)}
UNIV=universe()
def sigcover(E,C,v,known=None):
 if known is None:known=set()
 cyc,grp,cv=cycle_vectors(E,C)
 cut=[i for i,e in enumerate(E) if v in e];assert len(cut)==3
 omit=[next(j for j,e in enumerate(cut) if e in c) for c in C];assert sorted(omit)==[0,0,1,1,2,2]
 a=[]
 for j,p in enumerate(omit):
  edge=next(e for i,e in enumerate(cut) if i!=p)
  u=next(i for i,g in enumerate(grp) if g==j and cyc[i][edge])
  sign=cyc[u][edge]*(1 if E[edge][0]==v else -1)
  a.append((u,sign))
 found=set();calls=0
 for t in combinations(range(6),3):
  ps=[omit[j] for j in t]
  for x in itertools.product(range(5),repeat=3):
   if not sig_valid(ps,x):continue
   sig=canonical(ps,x)
   if sig in known or sig in found:continue
   fixed={a[j][0]:z*a[j][1]%5 for j,z in zip(t,x)}
   f,n,status=constrained_flow(E,cyc,grp,t,fixed);calls+=1
   assert status!='capped'
   if f is not None:verify_flow(E,cyc,grp,f,False);found.add(sig)
 return found,calls
def test(name,v=0):
 E=norm(DATA[name]['edges']);P=pm_list(E);it,st=covers(E,P);found=set();ncall=0;fixed=[]
 for i,ii in enumerate(it,1):
  C=[list(indices(P[j])) for j in ii]
  # first 10 cover exact sets for intersection diagnostic
  ff,c=sigcover(E,C,v);ncall+=c;found|=ff
  if i<=10:fixed.append(ff)
  if found==UNIV and i>=10:break
 print('SIG',name,'vertex',v,'univ',len(UNIV),'found',len(found),'covers_tested',i,'total_calls',ncall,'complete',found==UNIV or st['covers']==i,'first10_sizes',[len(x) for x in fixed],'first10_intersection',len(set.intersection(*fixed)),'min_pair_intersect',min((len(x&y) for x,y in combinations(fixed,2)),default=len(found)),flush=True)
 return found

def boundary(E,C,cyc,grp,t,v,x):
 cut=[i for i,e in enumerate(E) if v in e];out=[]
 for j in t:
  out.append(tuple(sum(cyc[i][e]*x[i]*(1 if E[e][0]==v else -1) for i,g in enumerate(grp) if g==j)%5 for e in cut))
 return tuple(out)
def multicut():
 E=norm(DATA['Petersen']['edges']);P=pm_list(E);it,S=covers(E,P);I=next(it);C=[list(indices(P[i])) for i in I];cyc,grp,cv=cycle_vectors(E,C)
 for t in combinations(range(6),3):
  active=[i for i,g in enumerate(grp) if g in t];V=range(10);points=[]
  for z in itertools.product(range(5),repeat=len(active)):
   x=[0]*len(cyc)
   for i,y in zip(active,z):x[i]=y
   if all(sum(x[i]*cyc[i][e] for i in active)%5 for e in range(len(E))):
    points.append(x)
  for v,w in combinations(V,2):
   if (v,w) in E:continue
   A={boundary(E,C,cyc,grp,t,v,x):x for x in points};B={boundary(E,C,cyc,grp,t,w,x):x for x in points};J={(boundary(E,C,cyc,grp,t,v,x),boundary(E,C,cyc,grp,t,w,x)) for x in points}
   diff=[(a,b) for a in sorted(A) for b in sorted(B) if (a,b) not in J]
   if diff:
    a,b=diff[0]
    print('MULTICUT',I,t,(v,w),'assignment_count',len(points),'sizes',len(A),len(B),len(J),'a',a,'b',b,'a_witness',A[a],'b_witness',B[b],flush=True);return (len(points),len(A),len(B),len(J),a,b)

ARCHIVE={'hog-57280-68': {'edges': [(0, 1), (0, 2), (0, 3), (1, 65), (1, 67), (2, 64), (2, 66), (3, 62), (3, 63), (4, 5), (4, 6), (4, 61), (5, 51), (5, 52), (6, 53), (6, 54), (7, 8), (7, 44), (7, 46), (8, 9), (8, 10), (9, 41), (9, 43), (10, 40), (10, 42), (11, 39), (11, 56), (11, 57), (12, 14), (12, 20), (12, 28), (13, 14), (13, 15), (13, 45), (14, 22), (15, 20), (15, 21), (16, 17), (16, 47), (16, 49), (17, 18), (17, 23), (18, 24), (18, 25), (19, 20), (19, 22), (19, 23), (21, 22), (21, 50), (23, 33), (24, 27), (24, 31), (25, 26), (25, 30), (26, 31), (26, 48), (27, 30), (27, 58), (28, 29), (28, 32), (29, 35), (29, 55), (30, 36), (31, 36), (32, 33), (32, 34), (33, 35), (34, 38), (34, 55), (35, 38), (36, 37), (37, 43), (37, 59), (38, 42), (39, 40), (39, 41), (40, 43), (41, 42), (44, 52), (44, 60), (45, 46), (45, 52), (46, 51), (47, 50), (47, 54), (48, 49), (48, 54), (49, 53), (50, 53), (51, 60), (55, 67), (56, 59), (56, 63), (57, 58), (57, 62), (58, 63), (59, 62), (60, 66), (61, 64), (61, 65), (64, 67), (65, 66)], 'sha256': '37c2651f7ac3222a5ee6720b0491bfbd19f4a8ef2bc79d39d2cd5ef42dd73e7e', 'source_cover': [[0, 6, 8, 9, 14, 18, 20, 21, 25, 30, 33, 34, 36, 39, 41, 42, 44, 53, 54, 57, 60, 64, 68, 70, 73, 76, 78, 83, 86, 89, 91, 94, 99, 100], [0, 5, 8, 9, 14, 17, 19, 23, 26, 30, 31, 35, 37, 42, 45, 48, 49, 52, 56, 60, 63, 65, 71, 73, 75, 81, 82, 84, 85, 90, 93, 96, 97, 99], [1, 3, 7, 11, 12, 15, 16, 22, 23, 25, 29, 32, 34, 38, 40, 46, 48, 50, 53, 55, 59, 61, 63, 66, 67, 72, 77, 78, 80, 87, 92, 93, 97, 100], [1, 4, 7, 10, 12, 18, 20, 22, 27, 28, 32, 39, 41, 43, 44, 47, 51, 55, 56, 59, 61, 66, 67, 70, 74, 77, 79, 81, 84, 88, 91, 95, 98, 101], [2, 4, 5, 11, 13, 15, 16, 21, 24, 27, 28, 33, 35, 38, 40, 46, 47, 51, 52, 57, 58, 62, 64, 68, 69, 71, 74, 79, 82, 85, 88, 92, 96, 101], [2, 3, 6, 10, 13, 17, 19, 24, 26, 29, 31, 36, 37, 43, 45, 49, 50, 54, 58, 62, 65, 69, 72, 75, 76, 80, 83, 86, 87, 89, 90, 94, 95, 98]], 'source_successes': 2}, 'putman-112-main': {'edges': [(0, 1), (0, 5), (0, 31), (1, 2), (1, 6), (2, 7), (2, 100), (3, 5), (3, 6), (3, 11), (4, 6), (4, 7), (4, 9), (5, 7), (8, 9), (8, 10), (8, 11), (9, 14), (10, 12), (10, 20), (11, 28), (12, 13), (12, 17), (13, 14), (13, 18), (14, 19), (15, 17), (15, 18), (15, 22), (16, 18), (16, 19), (16, 56), (17, 19), (20, 21), (20, 25), (21, 22), (21, 26), (22, 27), (23, 25), (23, 26), (23, 30), (24, 26), (24, 27), (24, 39), (25, 27), (28, 29), (28, 33), (29, 30), (29, 34), (30, 35), (31, 33), (31, 34), (32, 34), (32, 35), (32, 37), (33, 35), (36, 37), (36, 38), (36, 39), (37, 42), (38, 64), (38, 92), (39, 78), (40, 41), (40, 45), (40, 71), (41, 42), (41, 46), (42, 47), (43, 45), (43, 46), (43, 51), (44, 46), (44, 47), (44, 49), (45, 47), (48, 49), (48, 50), (48, 51), (49, 54), (50, 52), (50, 60), (51, 68), (52, 53), (52, 57), (53, 54), (53, 58), (54, 59), (55, 57), (55, 58), (55, 62), (56, 58), (56, 59), (57, 59), (60, 61), (60, 65), (61, 62), (61, 66), (62, 67), (63, 65), (63, 66), (63, 70), (64, 66), (64, 67), (65, 67), (68, 69), (68, 73), (69, 70), (69, 74), (70, 75), (71, 73), (71, 74), (72, 74), (72, 75), (72, 108), (73, 75), (76, 77), (76, 81), (76, 107), (77, 78), (77, 82), (78, 83), (79, 81), (79, 82), (79, 87), (80, 82), (80, 83), (80, 85), (81, 83), (84, 85), (84, 86), (84, 87), (85, 90), (86, 88), (86, 96), (87, 104), (88, 89), (88, 93), (89, 90), (89, 94), (90, 95), (91, 93), (91, 94), (91, 98), (92, 94), (92, 95), (93, 95), (96, 97), (96, 101), (97, 98), (97, 102), (98, 103), (99, 101), (99, 102), (99, 106), (100, 102), (100, 103), (101, 103), (104, 105), (104, 109), (105, 106), (105, 110), (106, 111), (107, 109), (107, 110), (108, 110), (108, 111), (109, 111)], 'sha256': 'eb2866f46c0065896d7b63b8d81a0d65e17d373e92e742ca1b22f75183128c83', 'source_cover': [[0, 5, 7, 10, 14, 19, 20, 22, 23, 27, 30, 35, 39, 43, 44, 47, 51, 54, 55, 57, 65, 66, 71, 72, 75, 76, 80, 85, 90, 91, 93, 94, 101, 102, 104, 105, 112, 115, 117, 120, 121, 124, 127, 130, 137, 138, 142, 145, 148, 149, 153, 156, 159, 160, 164, 166], [0, 6, 8, 12, 13, 15, 20, 22, 24, 25, 28, 31, 33, 40, 41, 44, 48, 50, 53, 58, 59, 60, 65, 67, 69, 73, 78, 79, 81, 83, 89, 93, 96, 100, 104, 106, 108, 109, 114, 116, 121, 122, 125, 129, 134, 135, 137, 138, 142, 145, 150, 151, 152, 160, 164, 167], [2, 3, 9, 10, 13, 14, 18, 23, 27, 31, 32, 34, 35, 39, 42, 46, 48, 49, 54, 58, 60, 64, 66, 70, 73, 76, 80, 82, 86, 87, 88, 95, 97, 98, 101, 108, 110, 113, 117, 119, 123, 126, 130, 132, 135, 136, 143, 144, 146, 148, 150, 154, 156, 161, 163, 166], [1, 4, 5, 9, 12, 15, 21, 25, 26, 29, 33, 37, 38, 41, 46, 47, 51, 53, 56, 61, 62, 64, 67, 68, 71, 74, 77, 83, 87, 88, 91, 94, 98, 99, 102, 106, 107, 111, 113, 116, 123, 127, 128, 131, 133, 139, 140, 141, 147, 151, 152, 155, 158, 162, 163, 165], [1, 3, 8, 11, 16, 17, 19, 21, 28, 29, 32, 36, 38, 42, 45, 49, 50, 52, 56, 61, 62, 63, 68, 69, 72, 78, 79, 81, 84, 86, 90, 92, 97, 99, 103, 105, 109, 110, 112, 118, 120, 122, 126, 131, 132, 133, 139, 143, 146, 147, 154, 155, 157, 158, 165, 167], [2, 4, 6, 7, 11, 16, 17, 18, 24, 26, 30, 34, 36, 37, 40, 43, 45, 52, 55, 57, 59, 63, 70, 74, 75, 77, 82, 84, 85, 89, 92, 95, 96, 100, 103, 107, 111, 114, 115, 118, 119, 124, 125, 128, 129, 134, 136, 140, 141, 144, 149, 153, 157, 159, 161, 162]], 'source_successes': 0, 'positive_cover': [[2, 4, 6, 7, 11, 14, 19, 20, 22, 24, 25, 28, 31, 36, 38, 42, 47, 52, 55, 58, 59, 60, 63, 71, 72, 75, 76, 80, 86, 87, 88, 95, 97, 98, 101, 105, 111, 114, 115, 118, 119, 124, 125, 128, 129, 134, 137, 138, 142, 145, 149, 153, 157, 159, 161, 162], [0, 5, 7, 10, 14, 19, 20, 21, 25, 26, 29, 35, 40, 41, 44, 48, 50, 53, 56, 61, 62, 64, 66, 70, 73, 76, 80, 82, 85, 90, 91, 93, 94, 101, 102, 104, 108, 110, 113, 116, 123, 127, 128, 131, 133, 139, 140, 141, 148, 149, 153, 156, 158, 162, 163, 165], [2, 3, 9, 10, 13, 15, 17, 21, 28, 29, 32, 33, 39, 43, 44, 46, 48, 49, 54, 57, 64, 67, 68, 71, 74, 77, 84, 85, 89, 92, 95, 96, 100, 103, 105, 109, 110, 112, 116, 121, 122, 125, 130, 132, 135, 136, 143, 144, 146, 147, 154, 155, 157, 161, 163, 166], [1, 4, 5, 9, 12, 15, 22, 23, 27, 30, 34, 36, 37, 40, 43, 45, 51, 54, 55, 57, 65, 66, 70, 74, 75, 77, 82, 83, 87, 88, 91, 94, 98, 99, 102, 107, 112, 115, 117, 120, 121, 124, 127, 130, 136, 140, 141, 144, 147, 151, 152, 155, 159, 160, 164, 166], [0, 6, 8, 12, 13, 16, 18, 23, 27, 31, 32, 34, 35, 39, 42, 46, 47, 51, 53, 58, 59, 60, 65, 67, 69, 73, 78, 79, 81, 83, 89, 93, 96, 100, 104, 106, 108, 109, 114, 117, 119, 123, 126, 129, 134, 135, 137, 138, 142, 145, 150, 151, 152, 160, 164, 167], [1, 3, 8, 11, 16, 17, 18, 24, 26, 30, 33, 37, 38, 41, 45, 49, 50, 52, 56, 61, 62, 63, 68, 69, 72, 78, 79, 81, 84, 86, 90, 92, 97, 99, 103, 106, 107, 111, 113, 118, 120, 122, 126, 131, 132, 133, 139, 143, 146, 148, 150, 154, 156, 158, 165, 167]], 'triple': (0, 3, 5), 'coefficients': [1, 0, 1, 3, 0, 2, 0, 4, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 2, 3, 2], 'flow': [4, 4, 2, 2, 2, 3, 4, 4, 4, 2, 4, 4, 2, 3, 2, 2, 1, 4, 4, 3, 3, 2, 2, 3, 4, 2, 2, 2, 1, 4, 4, 2, 4, 4, 4, 2, 2, 3, 2, 1, 2, 2, 1, 2, 1, 2, 1, 4, 3, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 3, 3, 4, 4, 4, 3, 3, 3, 1, 1, 4, 3, 3, 1, 2, 2, 2, 4, 2, 4, 1, 3, 4, 2, 2, 1, 1, 1, 2, 3, 1, 1, 3, 4, 4, 2, 2, 1, 1, 2, 4, 3, 3, 1, 2, 1, 3, 4, 1, 2, 4, 4, 4, 4, 3, 3, 3, 2, 4, 4, 4, 3, 3, 4, 3, 3, 4, 4, 2, 3, 4, 2, 4, 1, 1, 1, 2, 2, 4, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 4, 1, 1, 2, 3, 1, 1, 3, 1, 2, 4, 3, 3, 1, 4, 1, 3, 1, 2, 4], 'walk_covers': 45}, 'putman-112-d3': {'edges': [(0, 1), (0, 5), (0, 31), (1, 2), (1, 6), (2, 7), (2, 52), (3, 5), (3, 6), (3, 11), (4, 6), (4, 7), (4, 9), (5, 7), (8, 9), (8, 10), (8, 11), (9, 14), (10, 12), (10, 20), (11, 28), (12, 13), (12, 17), (13, 14), (13, 18), (14, 19), (15, 17), (15, 18), (15, 22), (16, 18), (16, 19), (16, 74), (17, 19), (20, 21), (20, 25), (21, 22), (21, 26), (22, 27), (23, 25), (23, 26), (23, 30), (24, 26), (24, 27), (24, 109), (25, 27), (28, 29), (28, 33), (29, 30), (29, 34), (30, 35), (31, 33), (31, 34), (32, 34), (32, 35), (32, 111), (33, 35), (36, 37), (36, 41), (36, 67), (37, 38), (37, 42), (38, 43), (38, 88), (39, 41), (39, 42), (39, 47), (40, 42), (40, 43), (40, 45), (41, 43), (44, 45), (44, 46), (44, 47), (45, 50), (46, 48), (46, 56), (47, 64), (48, 49), (48, 53), (49, 50), (49, 54), (50, 55), (51, 53), (51, 54), (51, 58), (52, 54), (52, 55), (53, 55), (56, 57), (56, 61), (57, 58), (57, 62), (58, 63), (59, 61), (59, 62), (59, 66), (60, 62), (60, 63), (60, 110), (61, 63), (64, 65), (64, 69), (65, 66), (65, 70), (66, 71), (67, 69), (67, 70), (68, 70), (68, 71), (68, 109), (69, 71), (72, 73), (72, 77), (72, 103), (73, 74), (73, 78), (74, 79), (75, 77), (75, 78), (75, 83), (76, 78), (76, 79), (76, 81), (77, 79), (80, 81), (80, 82), (80, 83), (81, 86), (82, 84), (82, 92), (83, 100), (84, 85), (84, 89), (85, 86), (85, 90), (86, 91), (87, 89), (87, 90), (87, 94), (88, 90), (88, 91), (89, 91), (92, 93), (92, 97), (93, 94), (93, 98), (94, 99), (95, 97), (95, 98), (95, 102), (96, 98), (96, 99), (96, 111), (97, 99), (100, 101), (100, 105), (101, 102), (101, 106), (102, 107), (103, 105), (103, 106), (104, 106), (104, 107), (104, 110), (105, 107), (108, 109), (108, 110), (108, 111)], 'sha256': '883cae9a7167e24acd42a76fa6b32570f87b75014a88a51a30d207bc814338d3', 'source_cover': [[0, 5, 7, 10, 16, 17, 19, 22, 24, 28, 30, 36, 38, 42, 45, 49, 50, 52, 58, 60, 61, 63, 68, 72, 75, 78, 79, 83, 86, 91, 92, 93, 98, 101, 103, 104, 109, 111, 116, 117, 120, 126, 127, 128, 134, 136, 140, 143, 144, 148, 151, 154, 158, 159, 161, 167], [0, 6, 8, 12, 13, 15, 20, 22, 23, 27, 30, 34, 35, 39, 42, 48, 49, 50, 54, 56, 61, 63, 66, 72, 73, 74, 80, 84, 87, 88, 94, 98, 99, 100, 104, 105, 107, 112, 115, 116, 119, 122, 125, 131, 135, 136, 139, 143, 144, 148, 151, 154, 158, 159, 161, 165], [2, 3, 9, 10, 13, 14, 18, 24, 25, 26, 31, 34, 36, 37, 40, 43, 46, 48, 53, 58, 59, 65, 66, 69, 71, 73, 78, 80, 84, 86, 89, 91, 95, 97, 100, 107, 110, 113, 115, 117, 121, 126, 127, 129, 131, 138, 139, 141, 145, 149, 152, 153, 155, 157, 162, 166], [1, 4, 6, 9, 11, 14, 18, 23, 28, 29, 32, 33, 39, 43, 44, 46, 47, 51, 53, 57, 60, 62, 65, 67, 70, 74, 79, 83, 87, 88, 92, 93, 96, 101, 102, 106, 108, 113, 114, 119, 120, 123, 124, 129, 132, 134, 135, 138, 145, 149, 152, 153, 155, 157, 162, 166], [1, 3, 8, 11, 16, 17, 19, 21, 27, 31, 32, 35, 40, 41, 44, 45, 51, 54, 55, 57, 59, 64, 67, 70, 75, 76, 77, 81, 82, 85, 90, 95, 96, 99, 103, 105, 108, 111, 118, 122, 123, 125, 130, 132, 133, 137, 140, 142, 146, 147, 150, 156, 160, 163, 164, 165], [2, 4, 5, 7, 12, 15, 20, 21, 25, 26, 29, 33, 37, 38, 41, 47, 52, 55, 56, 62, 64, 68, 69, 71, 76, 77, 81, 82, 85, 89, 90, 94, 97, 102, 106, 109, 110, 112, 114, 118, 121, 124, 128, 130, 133, 137, 141, 142, 146, 147, 150, 156, 160, 163, 164, 167]], 'source_successes': 0, 'positive_cover': [[0, 6, 9, 10, 13, 15, 17, 22, 24, 28, 30, 34, 36, 40, 42, 45, 51, 54, 55, 57, 59, 64, 67, 72, 73, 74, 80, 84, 87, 88, 94, 98, 99, 100, 104, 105, 107, 111, 116, 117, 120, 126, 127, 128, 134, 136, 140, 143, 144, 148, 151, 154, 158, 159, 161, 165], [0, 5, 7, 10, 14, 18, 20, 23, 28, 29, 32, 33, 40, 41, 44, 48, 50, 53, 58, 60, 61, 63, 68, 72, 75, 77, 81, 82, 85, 90, 95, 96, 99, 101, 103, 108, 113, 114, 118, 122, 123, 125, 130, 132, 133, 137, 140, 143, 145, 146, 149, 152, 157, 163, 164, 165], [1, 3, 8, 11, 16, 17, 19, 21, 27, 31, 32, 35, 39, 43, 44, 46, 47, 51, 53, 58, 59, 64, 68, 69, 71, 76, 77, 81, 82, 85, 89, 90, 94, 97, 102, 107, 110, 111, 119, 120, 123, 124, 128, 133, 138, 139, 141, 142, 148, 152, 153, 154, 158, 159, 161, 166], [2, 3, 8, 12, 13, 16, 18, 24, 25, 26, 31, 33, 37, 38, 41, 46, 48, 49, 54, 56, 62, 65, 66, 69, 71, 73, 78, 80, 84, 86, 89, 91, 95, 97, 100, 106, 109, 110, 113, 115, 117, 121, 126, 127, 129, 131, 137, 141, 144, 149, 150, 153, 155, 157, 162, 166], [1, 4, 5, 9, 12, 15, 21, 25, 26, 29, 34, 35, 39, 42, 45, 49, 50, 52, 56, 61, 63, 66, 70, 75, 76, 78, 79, 83, 86, 91, 92, 93, 98, 103, 104, 105, 109, 112, 115, 116, 119, 122, 125, 131, 135, 136, 139, 142, 146, 147, 150, 155, 156, 160, 162, 167], [2, 4, 6, 7, 11, 14, 19, 20, 22, 23, 27, 30, 36, 37, 38, 43, 47, 52, 55, 57, 60, 62, 65, 67, 70, 74, 79, 83, 87, 88, 92, 93, 96, 101, 102, 106, 108, 112, 114, 118, 121, 124, 129, 130, 132, 134, 135, 138, 145, 147, 151, 156, 160, 163, 164, 167]], 'triple': (3, 4, 5), 'coefficients': [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 0, 1, 4, 1, 3, 0, 0, 3, 2, 3, 2, 4, 4, 1, 2, 1], 'flow': [2, 1, 2, 1, 1, 2, 4, 1, 2, 2, 2, 1, 2, 2, 4, 2, 4, 1, 3, 4, 1, 2, 1, 1, 1, 2, 3, 1, 1, 3, 4, 3, 4, 3, 1, 2, 1, 3, 2, 2, 1, 2, 4, 4, 3, 3, 3, 1, 2, 2, 1, 1, 2, 4, 4, 4, 4, 2, 4, 1, 3, 3, 3, 2, 1, 2, 1, 3, 1, 4, 1, 3, 1, 2, 1, 2, 3, 2, 4, 4, 3, 1, 4, 4, 2, 3, 1, 3, 3, 4, 4, 4, 1, 4, 4, 2, 2, 1, 2, 3, 1, 2, 2, 4, 4, 2, 2, 4, 2, 4, 4, 3, 4, 3, 1, 2, 4, 4, 4, 2, 4, 3, 3, 3, 4, 4, 2, 2, 1, 3, 4, 3, 3, 2, 1, 4, 1, 3, 1, 1, 2, 4, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 4, 3, 1, 4, 4, 3, 3, 4, 1, 2, 4, 4], 'walk_covers': 156}}
EXPECT={'K4': (3, 1, {20: 1}), 'Petersen': (6, 1, {20: 1}), 'dot2': (19, 22, {16: 1, 17: 4, 18: 1, 19: 4, 20: 12}), 'dot3': (20, 24, {12: 2, 14: 2, 16: 4, 18: 4, 20: 12}), 'flower5': (32, 132, {10: 10, 12: 10, 14: 30, 15: 2, 16: 10, 18: 15, 19: 20, 20: 35}), 'Loupekine1': (36, 161, {8: 12, 13: 12, 15: 28, 17: 24, 18: 33, 20: 52}), 'Loupekine2': (36, 161, {6: 6, 12: 4, 13: 12, 15: 24, 16: 30, 18: 45, 19: 12, 20: 28}), 'CelminsSwart1': (56, 466, {4: 5, 5: 6, 6: 15, 7: 18, 8: 26, 9: 22, 10: 28, 11: 16, 12: 16, 13: 15, 14: 42, 15: 55, 16: 40, 17: 51, 18: 44, 19: 35, 20: 32}), 'CelminsSwart2': (59, 500, {2: 1, 3: 4, 4: 10, 5: 12, 6: 21, 7: 30, 8: 25, 9: 45, 10: 37, 11: 32, 12: 45, 13: 24, 14: 26, 15: 32, 16: 36, 17: 22, 18: 41, 19: 27, 20: 30}), 'flower7': (128, 13776, {0: 126, 1: 210, 2: 273, 3: 728, 4: 910, 5: 1022, 6: 1484, 7: 1162, 8: 1498, 9: 812, 10: 1078, 11: 630, 12: 651, 13: 644, 14: 588, 15: 112, 16: 532, 17: 252, 18: 455, 19: 252, 20: 357}), 'P10dotBlanusa1': (58, 480, {1: 4, 2: 8, 3: 8, 4: 16, 5: 12, 6: 14, 7: 30, 8: 26, 9: 26, 10: 34, 11: 32, 12: 42, 13: 46, 14: 36, 15: 32, 16: 16, 17: 10, 18: 18, 19: 18, 20: 52}), 'P10dotBlanusa2': (58, 556, {1: 1, 2: 7, 3: 4, 4: 6, 5: 17, 6: 14, 7: 14, 8: 26, 9: 22, 10: 34, 11: 35, 12: 34, 13: 44, 14: 60, 15: 51, 16: 38, 17: 46, 18: 22, 19: 30, 20: 51}), 'DoubleStar': (124, 7484, {0: 324, 1: 320, 2: 420, 3: 760, 4: 1080, 5: 560, 6: 520, 7: 480, 8: 540, 9: 720, 10: 840, 11: 200, 12: 420, 13: 40, 14: 60, 16: 140, 20: 60}), '3sum-P10-P10': (16, 8, {20: 8})}
HARD_WITNESSES={'DoubleStar': (124, 1, (0, 7, 69, 77, 101, 121), (0, 1, 2), [0, 4, 1, 3, 2, 2, 0, 0, 0, 0, 0, 0], [2, 4, 4, 1, 1, 2, 4, 1, 3, 1, 1, 3, 2, 4, 4, 2, 4, 3, 2, 4, 1, 1, 1, 3, 3, 1, 3, 3, 3, 3, 1, 2, 2, 4, 2, 4, 4, 3, 1, 1, 4, 2, 4, 1, 3]), 'Goldberg5': (584, 1, (1, 124, 262, 403, 501, 569), (0, 2, 4), [1, 1, 1, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 1, 0, 0], [1, 2, 2, 2, 4, 3, 4, 2, 1, 1, 1, 4, 3, 1, 4, 2, 2, 2, 2, 3, 4, 3, 3, 1, 2, 2, 1, 3, 4, 2, 3, 3, 2, 2, 1, 1, 1, 1, 2, 4, 4, 2, 3, 4, 1, 3, 1, 1, 2, 2, 2, 4, 1, 3, 1, 1, 2, 3, 1, 2]), 'Goldberg7': (6500, 1, (1, 2167, 3845, 4726, 5652, 6499), (0, 1, 2), [1, 2, 2, 2, 2, 0, 1, 1, 3, 3, 3, 3, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 2, 1, 3, 1, 3, 1, 4, 2, 3, 1, 1, 2, 1, 4, 4, 3, 1, 1, 1, 4, 2, 3, 3, 2, 1, 4, 2, 3, 1, 3, 4, 2, 1, 4, 4, 1, 3, 4, 2, 3, 1, 3, 3, 1, 2, 1, 3, 2, 4, 4, 2, 3, 1, 3, 4, 2, 1, 4, 4, 1, 3, 4, 2, 3, 1, 3, 3, 1, 2, 1, 3, 2, 4, 4, 2, 1, 1, 1, 2, 4, 1, 3]), 'Watkins': (1286, 1, (1, 378, 651, 822, 902, 1284), (0, 2, 3), [1, 2, 2, 2, 0, 0, 2, 1, 4, 4, 1, 1, 0, 0, 0, 0, 0, 0], [2, 1, 2, 4, 3, 1, 3, 2, 4, 2, 1, 2, 3, 3, 1, 1, 4, 3, 4, 2, 4, 4, 2, 4, 4, 3, 1, 1, 2, 2, 1, 3, 4, 4, 4, 1, 1, 2, 4, 1, 3, 1, 2, 2, 4, 3, 4, 3, 3, 1, 2, 1, 1, 1, 3, 4, 2, 4, 4, 4, 3, 3, 1, 3, 1, 2, 2, 3, 4, 1, 3, 4, 4, 3, 2]), 'Odd4': (560, 1, (224, 226, 423, 427, 432, 437), (0, 1, 2), [0, 1, 0, 3, 2, 1, 3, 2, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 4, 2, 1, 2, 3, 3, 4, 3, 1, 1, 4, 4, 2, 1, 1, 2, 3, 1, 1, 4, 3, 3, 4, 1, 3, 3, 4, 1, 1, 3, 4, 4, 2, 1, 2, 2, 2, 1, 2, 2, 4, 4, 3, 1, 1, 4, 2, 1, 2, 2, 4, 3, 1, 2, 2, 3, 1, 1, 3, 4, 3, 4, 3, 1]), 'G52a': (1662, 1, (20, 87, 874, 899, 1478, 1659), (0, 1, 2), [2, 2, 2, 1, 4, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 4, 3, 4, 4, 3, 1, 1, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 2, 4, 4, 3, 4, 2, 4, 2, 3, 4, 1, 1, 4, 2, 3, 1, 2, 1, 2, 4, 4, 3, 3, 4, 4, 3, 1, 4, 4, 1, 3, 3, 1, 3, 3, 4, 1, 2, 2, 4, 3, 4, 4, 4, 3, 4, 2, 2, 3, 4, 2, 1, 1, 1, 4, 1, 3, 3, 3, 2]), 'G52b': (1662, 1, (20, 87, 825, 891, 1542, 1647), (0, 1, 2), [1, 0, 2, 2, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 3, 3, 3, 1, 4, 4, 1, 3, 2, 1, 3, 3, 1, 2, 4, 3, 4, 2, 1, 1, 1, 1, 3, 1, 3, 2, 1, 4, 4, 1, 3, 3, 3, 1, 2, 1, 3, 1, 2, 4, 3, 1, 4, 4, 3, 1, 4, 4, 3, 3, 3, 1, 3, 1, 3, 2, 4, 3, 4, 4, 4, 4, 4, 2, 3, 4, 4, 3, 1, 2, 1, 4, 2, 2, 4, 2, 1]), 'SzekeresInitial': (1216, 5, (2, 56, 773, 795, 1183, 1195), (0, 3, 5), [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2], [3, 3, 4, 4, 4, 4, 4, 3, 1, 3, 4, 3, 4, 4, 3, 1, 3, 1, 1, 1, 2, 4, 3, 3, 4, 4, 4, 1, 3, 1, 3, 1, 2, 4, 3, 1, 3, 3, 1, 2, 1, 3, 3, 3, 1, 2, 4, 2, 3, 1, 4, 4, 2, 1, 4, 2, 1, 2, 1, 4, 4, 2, 2, 3, 3, 3, 3, 1, 3, 3, 3, 3, 4, 2, 1]), '3sum-P10-P10': (16, 1, (1, 2, 6, 9, 11, 14), (0, 1, 2), [0, 2, 3, 4, 1, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 3, 3, 3, 1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 3, 1, 2, 2, 4, 1, 1, 2, 3, 3, 1, 1, 2]), '3sum-B1-B2': (158, 1, (10, 46, 85, 108, 125, 152), (0, 1, 2), [0, 4, 1, 1, 4, 1, 1, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 4, 3, 2, 1, 4, 3, 2, 2, 2, 4, 1, 4, 2, 1, 4, 3, 3, 3, 1, 2, 4, 3, 3, 1, 2, 4, 1, 1, 3, 2, 4, 3, 4, 2, 4, 2, 3, 1, 2, 1, 1, 3, 2, 1, 3, 1, 1, 3, 3, 4]), '3sum-chain': (682, 1, (60, 117, 398, 447, 526, 577), (0, 1, 2), [2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 2, 4, 2, 2, 2, 1, 1, 4, 4, 2, 4, 3, 1, 1, 1, 3, 3, 1, 2, 4, 2, 2, 4, 2, 4, 3, 3, 4, 4, 4, 3, 2, 2, 1, 2, 2, 1, 3, 4, 3, 1, 2, 3, 1, 2, 1, 2, 1, 2, 3, 4, 4, 1, 2, 2, 4, 1, 1, 2, 2, 2, 1, 2, 2]), '2sum-P10-B1': (68, 1, (4, 26, 37, 53, 59, 62), (0, 1, 2), [1, 0, 0, 1, 1, 2, 1, 2, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 4, 2, 2, 1, 3, 4, 1, 2, 4, 4, 4, 4, 3, 3, 1, 3, 3, 3, 1, 2, 4, 2, 2, 4, 2, 1, 4, 4, 4, 1, 1, 3, 3, 4, 3, 1, 3, 3, 3, 4]), '2sum-chain': (1148, 1, (24, 130, 655, 725, 801, 968), (0, 1, 3), [1, 0, 0, 4, 1, 3, 1, 1, 3, 0, 0, 0, 0, 0, 0, 1, 2, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0], [4, 2, 4, 2, 1, 2, 3, 4, 3, 2, 1, 1, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 3, 2, 2, 1, 1, 2, 2, 4, 4, 3, 3, 4, 1, 2, 3, 2, 4, 4, 2, 2, 1, 2, 2, 1, 3, 4, 4, 3, 4, 4, 4, 2, 2, 3, 4, 4, 4, 2, 1, 2, 1, 2, 1, 2, 3, 3, 3, 3, 3, 4]), '4sum-P10dotP10dotB1': (194, 1, (9, 52, 102, 136, 147, 193), (0, 1, 3), [0, 3, 0, 1, 0, 0, 2, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0], [3, 3, 4, 1, 2, 4, 2, 3, 1, 4, 4, 3, 4, 1, 2, 2, 2, 2, 3, 4, 2, 4, 3, 3, 4, 2, 4, 3, 3, 4, 2, 4, 3, 1, 3, 3, 1, 3, 4, 4, 1, 2, 2, 4, 3, 2, 3, 1, 1, 1, 2]), '4sum-P10dotP10dotB2': (177, 1, (6, 63, 92, 101, 138, 152), (0, 1, 5), [4, 1, 1, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 3], [1, 1, 3, 3, 3, 4, 4, 3, 1, 3, 3, 4, 4, 2, 1, 2, 3, 3, 2, 4, 3, 2, 4, 2, 1, 4, 1, 1, 1, 2, 2, 3, 1, 2, 4, 3, 4, 4, 4, 2, 3, 3, 2, 3, 1, 2, 4, 3, 1, 2, 1]), 'G60a': (4665, 1, (2, 114, 3167, 3182, 4251, 4396), (0, 2, 5), [1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1], [1, 1, 3, 3, 3, 1, 2, 4, 2, 4, 2, 4, 4, 1, 2, 4, 4, 3, 4, 2, 1, 1, 1, 2, 2, 2, 2, 3, 4, 3, 2, 2, 3, 4, 2, 1, 1, 1, 1, 1, 3, 1, 2, 4, 3, 2, 2, 4, 3, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 4, 4, 3, 1, 3, 4, 2, 2, 2, 4, 3, 1, 3, 4, 2, 2, 2, 1, 2, 1, 4, 4, 2, 2, 2, 4, 3, 3, 4, 3, 4]), 'G60b': (4665, 1, (2, 114, 3167, 3182, 4251, 4396), (0, 2, 5), [1, 1, 1, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2], [1, 1, 3, 3, 3, 1, 2, 4, 2, 4, 2, 4, 4, 1, 2, 4, 4, 3, 4, 2, 1, 1, 1, 2, 2, 2, 2, 3, 4, 3, 2, 2, 1, 1, 3, 3, 2, 1, 3, 4, 4, 2, 1, 3, 3, 1, 2, 3, 3, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 4, 4, 3, 1, 3, 4, 2, 2, 2, 4, 3, 1, 3, 4, 2, 2, 2, 1, 2, 1, 4, 4, 2, 2, 2, 4, 3, 3, 4, 3, 4]), '2sum-P10-SzekeresInitial': (3904, 25, (4, 113, 2262, 2351, 3773, 3820), (0, 3, 5), [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 2, 1, 2], [4, 4, 2, 3, 4, 3, 4, 4, 2, 2, 1, 2, 2, 1, 3, 1, 3, 4, 4, 4, 4, 4, 3, 1, 3, 4, 3, 4, 4, 3, 1, 3, 1, 1, 1, 2, 4, 3, 3, 4, 4, 4, 1, 3, 1, 3, 1, 2, 4, 3, 1, 3, 3, 1, 2, 1, 3, 3, 3, 1, 2, 4, 2, 3, 1, 4, 4, 2, 1, 4, 2, 1, 2, 1, 4, 4, 2, 2, 3, 3, 3, 3, 1, 3, 3, 3, 3, 4, 2, 1]), '3sum-P10-SzekeresInitial': (3008, 1, (208, 673, 1028, 1688, 2335, 2719), (0, 1, 2), [1, 0, 3, 0, 1, 1, 0, 3, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 4, 3, 1, 2, 3, 3, 4, 4, 1, 1, 3, 1, 3, 3, 4, 4, 2, 1, 2, 2, 1, 1, 3, 4, 2, 4, 2, 2, 1, 2, 2, 1, 4, 4, 2, 4, 2, 2, 3, 3, 1, 4, 3, 3, 4, 1, 2, 1, 2, 2, 2, 2, 3, 4, 4, 3, 1, 2, 1, 3, 4, 1, 2, 3, 2, 4, 4, 3, 1, 2, 4, 3, 2, 2, 4, 3, 1, 4, 1, 2, 3, 2, 4, 4, 3, 4]), '4sum-P10-SzekeresInitial': (3664, 1, (2, 186, 1398, 2463, 3509, 3647), (0, 1, 2), [1, 0, 2, 1, 1, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0], [4, 3, 3, 3, 1, 2, 1, 1, 1, 2, 1, 3, 3, 3, 1, 2, 4, 4, 2, 3, 4, 4, 4, 2, 2, 2, 1, 3, 2, 1, 2, 1, 1, 3, 3, 4, 3, 3, 3, 4, 1, 1, 1, 1, 4, 4, 3, 4, 1, 1, 3, 3, 3, 4, 3, 3, 2, 1, 3, 4, 2, 1, 1, 1, 2, 4, 1, 2, 2, 4, 2, 3, 1, 4, 4, 3, 4, 4, 1, 3, 3, 2, 3, 3, 1, 1, 3]), '2sum-P10-G52a': (5656, 1, (176, 231, 2760, 2774, 5585, 5653), (0, 2, 5), [1, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 1], [2, 4, 4, 1, 3, 1, 2, 4, 4, 3, 1, 3, 1, 1, 2, 2, 2, 2, 3, 3, 1, 2, 3, 3, 1, 1, 1, 2, 3, 4, 4, 3, 1, 1, 2, 4, 2, 1, 3, 3, 3, 3, 1, 1, 1, 3, 3, 1, 2, 2, 4, 2, 4, 4, 4, 4, 3, 1, 2, 1, 3, 4, 4, 4, 4, 2, 4, 2, 1, 2, 2, 1, 1, 2, 4, 3, 4, 3, 4, 3, 2, 3, 4, 2, 1, 3, 4, 1, 2, 2, 2, 4, 3]), '3sum-P10-G52a': (4222, 1, (240, 274, 2172, 2181, 4009, 4049), (0, 2, 5), [2, 3, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1], [4, 2, 4, 2, 2, 3, 4, 1, 2, 4, 2, 4, 4, 3, 1, 2, 2, 3, 4, 1, 2, 3, 1, 3, 4, 2, 1, 1, 2, 4, 1, 1, 4, 2, 2, 4, 2, 2, 3, 4, 1, 3, 4, 2, 2, 2, 1, 1, 2, 1, 3, 4, 4, 3, 1, 2, 1, 3, 4, 4, 4, 4, 2, 4, 2, 3, 1, 3, 4, 2, 1, 3, 2, 4, 4, 4, 4, 2, 3, 4, 2, 1, 3, 4, 1, 2, 2, 2, 4, 3]), '4sum-P10-G52a': (5490, 1, (3, 328, 2860, 3029, 4908, 5479), (1, 2, 4), [0, 0, 1, 4, 3, 3, 0, 0, 0, 0, 2, 0, 0], [1, 2, 2, 2, 4, 1, 1, 3, 3, 3, 4, 3, 1, 4, 4, 3, 3, 3, 1, 2, 2, 2, 2, 1, 2, 3, 1, 2, 4, 2, 1, 3, 3, 3, 1, 1, 1, 1, 4, 3, 1, 1, 2, 4, 1, 1, 4, 2, 2, 4, 2, 2, 3, 1, 2, 2, 4, 3, 4, 4, 4, 3, 4, 2, 2, 4, 4, 3, 3, 1, 1, 2, 2, 4, 4, 4, 4, 1, 4, 2, 1, 3, 4, 2, 3, 4, 3, 4, 4, 3]), '2sum-P10-G52b': (5656, 1, (176, 257, 2805, 3294, 5042, 5611), (0, 1, 3), [0, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 3, 1, 3, 3, 4, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2, 3, 3, 1, 3, 4, 2, 3, 1, 2, 1, 1, 2, 4, 3, 1, 2, 1, 3, 4, 4, 4, 3, 3, 3, 3, 2, 4, 3, 4, 1, 2, 3, 3, 4, 4, 1, 3, 3, 4, 4, 3, 1, 2, 1, 3, 4, 4, 4, 2, 4, 2, 4, 3, 3, 1, 4, 4, 3, 1, 4, 4, 2, 4, 2, 3, 2, 1, 1, 1, 2, 4, 4, 2, 4, 2, 4, 3]), '3sum-P10-G52b': (4222, 1, (240, 296, 2202, 2297, 3883, 4017), (0, 1, 2), [2, 2, 2, 1, 0, 2, 4, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 4, 1, 1, 3, 3, 1, 2, 2, 4, 4, 3, 1, 3, 2, 2, 3, 4, 4, 4, 2, 2, 4, 3, 1, 2, 4, 3, 4, 2, 1, 1, 1, 2, 2, 2, 2, 3, 1, 2, 1, 3, 4, 2, 1, 1, 1, 3, 3, 1, 3, 4, 2, 2, 3, 4, 2, 1, 3, 4, 3, 4, 3, 1, 2, 3, 1, 1, 2, 3, 3, 4, 4, 4, 2, 4, 2, 3, 4, 2, 1, 1, 1, 4, 1, 3, 3, 3, 2]), '4sum-P10-G52b': (5490, 3, (3, 272, 2717, 2908, 5254, 5434), (0, 3, 4), [0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 0, 0], [1, 1, 3, 4, 2, 1, 3, 4, 2, 4, 2, 4, 3, 2, 4, 4, 1, 2, 3, 3, 4, 3, 1, 1, 1, 1, 3, 3, 4, 4, 3, 1, 2, 1, 1, 2, 1, 3, 2, 2, 2, 4, 3, 4, 2, 1, 1, 1, 1, 3, 1, 3, 2, 1, 1, 3, 3, 1, 2, 4, 2, 2, 4, 2, 1, 2, 4, 3, 1, 3, 4, 2, 1, 3, 1, 2, 2, 3, 1, 2, 2, 4, 4, 3, 1, 4, 3, 1, 3, 1]), 'flower9': (512, 1, (87, 91, 200, 204, 509, 510), (0, 1, 2), [4, 1, 3, 1, 2, 1, 0, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 4, 3, 3, 3, 2, 2, 1, 3, 1, 4, 4, 2, 4, 2, 3, 3, 1, 1, 3, 3, 4, 1, 1, 3, 1, 4, 2, 2, 4, 2, 4, 3, 4, 1, 1, 3, 1, 4, 2, 2, 4, 2, 4, 3, 4, 1, 1, 3, 1])}

def main():
 # Fully exhaustive unordered-cover histograms, not individual witness claims.
 total=bad=0
 for name,expected in EXPECT.items():
  E=HARD_GRAPHS[name] if name in HARD_GRAPHS else GLUE_GRAPHS[name] if name in GLUE_GRAPHS else norm(DATA[name]['edges'])
  got=fastall(name,E)
  assert got[:3]==expected
  total+=got[1];bad+=got[2].get(0,0)
 print("ALL-COVER TOTAL",len(EXPECT),total,bad,"fixed-cover failures")
 # Exact witness certificates for all larger/glued hard graphs.
 for name,(p,i,C,t,x,f) in HARD_WITNESSES.items():
  E=HARD_GRAPHS[name] if name in HARD_GRAPHS else GLUE_GRAPHS[name]
  graphcheck(E);P=pm_list(E);assert len(P)==p
  it,stats=covers(E,P)
  for j in range(i):
   CC=next(it)
   cy,gr,cv=cycle_vectors(E,[list(indices(P[k])) for k in CC])
   if j<i-1:
    for T in combinations(range(6),3):
     y,n,s=solve_flow(E,cy,gr,active=T);assert y is None and s=='exhaustive UNSAT'
  assert CC==C
  C=[list(indices(P[k])) for k in C];verify_matching_cover(E,C)
  assert len({g for g,y in zip(gr,x) if y})<=3 and verify_flow(E,cy,gr,x,False)==f
  print("HARD POSITIVE",name,max(max(e) for e in E)+1,p,i,t)
 # Primary-source replacement W -> doubled W: exact multipole comparison.
 R,_,_=multipole(WE,WP)
 WR={(a,b,h,g) for a,b,c,d in R for e,f,g,h in R if c==f and d==e}
 i1,i2,o1,o2=WP
 E=norm(list(WE)+[(a+8,b+8) for a,b in WE]+[(o1,i2+8),(o2,i1+8)])
 R2,n,s=multipole(E,[i1,i2,o2+8,o1+8])
 assert WR==R2==R and (len(R),n,s)==(315,3796,1560)
 FR=F_relation(R2)
 assert test_G52_pcolor(FR,True)==test_G52_pcolor(FR,False)==(0,0)
 print("G60 multipole exact",len(R),n,s)
 # Three named source-archive graphs; exact graph and cover verification.
 for name,r in ARCHIVE.items():
  E=norm(r['edges']);graphcheck(E);C=r['source_cover'];verify_matching_cover(E,C)
  cy,gr,cv=cycle_vectors(E,C);count=0
  for t in combinations(range(6),3):
   x,k,status=solve_flow(E,cy,gr,active=t)
   assert status!='capped'
   if x is not None:verify_flow(E,cy,gr,x,False);count+=1
  assert count==r['source_successes']
  if 'positive_cover' in r:
   C=r['positive_cover'];verify_matching_cover(E,C)
   cy,gr,cv=cycle_vectors(E,C);x=r['coefficients'];t=r['triple']
   assert set(g for g,y in zip(gr,x) if y)<=set(t) and verify_flow(E,cy,gr,x,False)==r['flow']
  else:assert count>0
  print("ARCHIVE POSITIVE",name,"source-cover successes",count,"witness-cover",r.get('walk_covers','source'))
 # Exact cut signatures and labeled multicuts.
 assert len(UNIV)==69 and Counter(tuple(sorted(map(len,s))) for s in UNIV)=={(0,1,2):54,(1,1,1):15}
 S=[test(name) for name in ['Petersen','dot2','dot3','flower5']]
 assert list(map(len,S))==[63,65,65,69] and len(set.intersection(*S))==63
 got=multicut()
 assert got[:4]==(240,48,48,200)
 print("PASS")
if __name__=="__main__":main()

```

## Observed replay output

```text
STARTFAST K4 PM 3
DONEFAST K4 PM 3 covers 1 nodes {'nodes': 4, 'covers': 1} triple_histogram {20: 1} distinct_triples 7 flowNodes 28 firstgood ((0, 0, 1, 1, 2, 2), (0, 1, 2), [0, 2, 1]) firstbad None
STARTFAST Petersen PM 6
DONEFAST Petersen PM 6 covers 1 nodes {'nodes': 7, 'covers': 1} triple_histogram {20: 1} distinct_triples 20 flowNodes 128 firstgood ((0, 1, 2, 3, 4, 5), (0, 1, 2), [2, 1, 1, 2, 0, 1]) firstbad None
STARTFAST dot2 PM 19
DONEFAST dot2 PM 19 covers 22 nodes {'nodes': 70, 'covers': 22} triple_histogram {16: 1, 17: 4, 18: 1, 19: 4, 20: 12} distinct_triples 310 flowNodes 1990 firstgood ((1, 6, 8, 10, 15, 16), (0, 1, 2), [1, 1, 0, 0, 2, 1, 2]) firstbad None
STARTFAST dot3 PM 20
DONEFAST dot3 PM 20 covers 24 nodes {'nodes': 67, 'covers': 24} triple_histogram {12: 2, 14: 2, 16: 4, 18: 4, 20: 12} distinct_triples 336 flowNodes 2176 firstgood ((4, 5, 8, 12, 16, 17), (0, 1, 2), [0, 2, 1, 1, 2, 1]) firstbad None
STARTFAST flower5 PM 32
DONEFAST flower5 PM 32 covers 132 nodes {'nodes': 368, 'covers': 132} triple_histogram {10: 10, 12: 10, 14: 30, 15: 2, 16: 10, 18: 15, 19: 20, 20: 35} distinct_triples 1680 flowNodes 13351 firstgood ((7, 11, 12, 16, 29, 30), (0, 1, 2), [0, 1, 4, 1, 2, 3]) firstbad None
STARTFAST Loupekine1 PM 36
DONEFAST Loupekine1 PM 36 covers 161 nodes {'nodes': 400, 'covers': 161} triple_histogram {8: 12, 13: 12, 15: 28, 17: 24, 18: 33, 20: 52} distinct_triples 1754 flowNodes 13013 firstgood ((3, 4, 12, 23, 25, 34), (0, 1, 2), [1, 1, 1, 0, 2, 2]) firstbad None
STARTFAST Loupekine2 PM 36
DONEFAST Loupekine2 PM 36 covers 161 nodes {'nodes': 409, 'covers': 161} triple_histogram {6: 6, 12: 4, 13: 12, 15: 24, 16: 30, 18: 45, 19: 12, 20: 28} distinct_triples 1768 flowNodes 13569 firstgood ((4, 5, 21, 22, 26, 28), (0, 1, 2), [1, 1, 3, 0, 0, 2, 2]) firstbad None
STARTFAST CelminsSwart1 PM 56
DONEFAST CelminsSwart1 PM 56 covers 466 nodes {'nodes': 1123, 'covers': 466} triple_histogram {4: 5, 5: 6, 6: 15, 7: 18, 8: 26, 9: 22, 10: 28, 11: 16, 12: 16, 13: 15, 14: 42, 15: 55, 16: 40, 17: 51, 18: 44, 19: 35, 20: 32} distinct_triples 4392 flowNodes 37194 firstgood ((1, 3, 17, 30, 49, 55), (0, 1, 2), [0, 1, 2, 1, 1, 2]) firstbad None
STARTFAST CelminsSwart2 PM 59
DONEFAST CelminsSwart2 PM 59 covers 500 nodes {'nodes': 1311, 'covers': 500} triple_histogram {2: 1, 3: 4, 4: 10, 5: 12, 6: 21, 7: 30, 8: 25, 9: 45, 10: 37, 11: 32, 12: 45, 13: 24, 14: 26, 15: 32, 16: 36, 17: 22, 18: 41, 19: 27, 20: 30} distinct_triples 5108 flowNodes 44189 firstgood ((7, 10, 25, 30, 45, 48), (0, 1, 2), [2, 2, 1, 0, 1, 1]) firstbad None
STARTFAST flower7 PM 128
DONEFAST flower7 PM 128 covers 13776 nodes {'nodes': 27485, 'covers': 13776} triple_histogram {0: 126, 1: 210, 2: 273, 3: 728, 4: 910, 5: 1022, 6: 1484, 7: 1162, 8: 1498, 9: 812, 10: 1078, 11: 630, 12: 651, 13: 644, 14: 588, 15: 112, 16: 532, 17: 252, 18: 455, 19: 252, 20: 357} distinct_triples 85680 flowNodes 949493 firstgood ((23, 27, 50, 54, 125, 126), (0, 1, 2), [0, 1, 4, 1, 2, 3]) firstbad (14, 23, 47, 70, 95, 125)
STARTFAST P10dotBlanusa1 PM 58
DONEFAST P10dotBlanusa1 PM 58 covers 480 nodes {'nodes': 932, 'covers': 480} triple_histogram {1: 4, 2: 8, 3: 8, 4: 16, 5: 12, 6: 14, 7: 30, 8: 26, 9: 26, 10: 34, 11: 32, 12: 42, 13: 46, 14: 36, 15: 32, 16: 16, 17: 10, 18: 18, 19: 18, 20: 52} distinct_triples 4720 flowNodes 44124 firstgood ((11, 15, 25, 35, 44, 49), (0, 1, 2), [1, 0, 1, 1, 2, 2]) firstbad None
STARTFAST P10dotBlanusa2 PM 58
DONEFAST P10dotBlanusa2 PM 58 covers 556 nodes {'nodes': 1149, 'covers': 556} triple_histogram {1: 1, 2: 7, 3: 4, 4: 6, 5: 17, 6: 14, 7: 14, 8: 26, 9: 22, 10: 34, 11: 35, 12: 34, 13: 44, 14: 60, 15: 51, 16: 38, 17: 46, 18: 22, 19: 30, 20: 51} distinct_triples 4900 flowNodes 42805 firstgood ((5, 20, 24, 34, 47, 49), (0, 1, 2), [2, 1, 1, 0, 0, 2, 1, 2]) firstbad None
STARTFAST DoubleStar PM 124
DONEFAST DoubleStar PM 124 covers 7484 nodes {'nodes': 16477, 'covers': 7484} triple_histogram {0: 324, 1: 320, 2: 420, 3: 760, 4: 1080, 5: 560, 6: 520, 7: 480, 8: 540, 9: 720, 10: 840, 11: 200, 12: 420, 13: 40, 14: 60, 16: 140, 20: 60} distinct_triples 58920 flowNodes 649241 firstgood ((0, 7, 69, 77, 101, 121), (0, 1, 2), [0, 2, 2, 3, 4, 1]) firstbad (0, 15, 67, 71, 110, 120)
STARTFAST 3sum-P10-P10 PM 16
DONEFAST 3sum-P10-P10 PM 16 covers 8 nodes {'nodes': 31, 'covers': 8} triple_histogram {20: 8} distinct_triples 112 flowNodes 960 firstgood ((1, 2, 6, 9, 11, 14), (0, 1, 2), [0, 2, 3, 4, 1, 1, 2, 1, 2]) firstbad None
ALL-COVER TOTAL 14 23772 450 fixed-cover failures
HARD POSITIVE DoubleStar 30 124 1 (0, 1, 2)
HARD POSITIVE Goldberg5 40 584 1 (0, 2, 4)
HARD POSITIVE Goldberg7 56 6500 1 (0, 1, 2)
HARD POSITIVE Watkins 50 1286 1 (0, 2, 3)
HARD POSITIVE Odd4 44 560 1 (0, 1, 2)
HARD POSITIVE G52a 52 1662 1 (0, 1, 2)
HARD POSITIVE G52b 52 1662 1 (0, 1, 2)
HARD POSITIVE SzekeresInitial 50 1216 5 (0, 3, 5)
HARD POSITIVE 3sum-P10-P10 18 16 1 (0, 1, 2)
HARD POSITIVE 3sum-B1-B2 34 158 1 (0, 1, 2)
HARD POSITIVE 3sum-chain 44 682 1 (0, 1, 2)
HARD POSITIVE 2sum-P10-B1 28 68 1 (0, 1, 2)
HARD POSITIVE 2sum-chain 48 1148 1 (0, 1, 3)
HARD POSITIVE 4sum-P10dotP10dotB1 34 194 1 (0, 1, 3)
HARD POSITIVE 4sum-P10dotP10dotB2 34 177 1 (0, 1, 5)
HARD POSITIVE G60a 60 4665 1 (0, 2, 5)
HARD POSITIVE G60b 60 4665 1 (0, 2, 5)
HARD POSITIVE 2sum-P10-SzekeresInitial 60 3904 25 (0, 3, 5)
HARD POSITIVE 3sum-P10-SzekeresInitial 58 3008 1 (0, 1, 2)
HARD POSITIVE 4sum-P10-SzekeresInitial 58 3664 1 (0, 1, 2)
HARD POSITIVE 2sum-P10-G52a 62 5656 1 (0, 2, 5)
HARD POSITIVE 3sum-P10-G52a 60 4222 1 (0, 2, 5)
HARD POSITIVE 4sum-P10-G52a 60 5490 1 (1, 2, 4)
HARD POSITIVE 2sum-P10-G52b 62 5656 1 (0, 1, 3)
HARD POSITIVE 3sum-P10-G52b 60 4222 1 (0, 1, 2)
HARD POSITIVE 4sum-P10-G52b 60 5490 3 (0, 3, 4)
HARD POSITIVE flower9 36 512 1 (0, 1, 2)
G60 multipole exact 315 3796 1560
ARCHIVE POSITIVE hog-57280-68 source-cover successes 2 witness-cover source
ARCHIVE POSITIVE putman-112-main source-cover successes 0 witness-cover 45
ARCHIVE POSITIVE putman-112-d3 source-cover successes 0 witness-cover 156
SIG Petersen vertex 0 univ 69 found 63 covers_tested 1 total_calls 146 complete True first10_sizes [63] first10_intersection 63 min_pair_intersect 63
SIG dot2 vertex 0 univ 69 found 65 covers_tested 22 total_calls 11253 complete True first10_sizes [51, 44, 45, 34, 48, 36, 46, 33, 61, 52] first10_intersection 18 min_pair_intersect 23
SIG dot3 vertex 0 univ 69 found 65 covers_tested 24 total_calls 14084 complete True first10_sizes [49, 32, 52, 52, 39, 39, 30, 52, 52, 39] first10_intersection 7 min_pair_intersect 14
SIG flower5 vertex 0 univ 69 found 69 covers_tested 91 total_calls 56574 complete True first10_sizes [44, 32, 36, 48, 30, 44, 38, 55, 46, 31] first10_intersection 1 min_pair_intersect 14
MULTICUT (0, 1, 2, 3, 4, 5) (0, 1, 2) (0, 2) assignment_count 240 sizes 48 48 200 a ((0, 0, 0), (0, 1, 4), (1, 0, 4)) b ((0, 0, 0), (1, 0, 4), (0, 1, 4)) a_witness [0, 2, 1, 4, 1, 3, 0, 0, 0, 0, 0, 0] b_witness [0, 4, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0]
PASS

```
