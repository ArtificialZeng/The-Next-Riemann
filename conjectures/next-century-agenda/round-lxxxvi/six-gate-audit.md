<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->
# Round LXXXVI — Six-gate post-mortem: the triangle-expansion obstruction

## Verdict

**Withdraw the universal three-complement-current law.** It fails on a 22-vertex bridgeless cubic graph. Increasing the number of active labels to four or five does not cure the universal statement: the fully truncated Petersen graph has no six-complement-current witness over F5 at all, even though it has a Berge–Fulkerson double cover and an ordinary nowhere-zero 5-flow. This is a genuine graph-level obstruction, not the fixed-cover or cut-signature obstruction reported in Phase 2. No new Master seat is earned. The previously established infinite families, finite examples, and structural Lean reductions remain valid; their hypotheses and scopes must not be changed.

## 1. Exact forced-cover reduction

Let P denote the Petersen graph, with vertices 0–4 on the outer cycle, spokes i–(i+5), and inner cycle given by step 2 modulo five. For a subset S of its vertices, replace each vertex v in S by a triangle, with one port for each of the three original incident edges, and attach those original edges to their corresponding ports. Denote this graph by P[S]. It has 10+2|S| vertices and 15+3|S| edges.

Every matching on a replacement triangle uses either one or three external edges: the triangle has three vertices, and the number left uncovered externally must be even if they are matched internally. In a six-matching double cover, the three external edges collectively carry exactly six matching incidences. Since each matching uses at least one external edge, each uses exactly one. It follows that each matching projects to an original perfect matching on P, and the remaining two triangle vertices must be joined by their unique internal matching edge. Conversely each of P's matchings lifts uniquely in this way. The six original perfect matchings of P are enumerated by the finite recursion below. Exact six-multiset enumeration shows there is precisely one base double cover, consisting once of each of the six distinct matchings. The projection/lift argument therefore proves that **P[S] has exactly one six-matching double cover, up to relabeling**, for every S, including the two particular counterexamples and the full truncation. This quantifier reduction is not a heuristic restriction to one convenient cover.

The graph P[S] is simple, cubic, connected and bridgeless: P is bridgeless; deleting an external edge leaves a connected base graph, and the connected replacement triangles lift each remaining base path to a path; deleting an internal triangle edge retains a connected path through that triangle's other two edges. Thus every counterexample lies within the frozen graph class.

## 2. Exhaustive arithmetic model

For every base matching complement, Petersen has exactly two disjoint pentagonal cycles. Orient each cycle deterministically, beginning at its least vertex. A conserved current on a cycle over Z/q is constant along the chosen directed orientation; hence the 12 scalar cycle coefficients parameterize **all** complementary currents of the unique cover. No restriction on these scalars (such as mandatory nonzero coefficients on each selected cycle) is imposed.

At an expanded vertex, fix the port order by the original edge order. Within one matching layer, let p be the port chosen by its matching, and let g_a denote the outward external current on port a. The other two external currents are opposite and the chosen port has external current zero. The triangle edge a→b has current g_b if p=a, −g_a if p=b, and zero if p belongs to neither endpoint (in the latter case the edge is in that matching). This formula exhausts the possibilities: the complement of the matching at a triangle is the unique path joining the two unchosen external ports through the chosen port. It preserves divergence at each newly introduced vertex. Conversely every complementary current on the expanded graph projects to a conserved current on the base pentagons and satisfies this formula, by vertex balance on the complement paths.

In aggregated form, choose consistent cyclic signs for the three omitted-port groups. The three external currents are pairwise differences of the three signed group sums x,y,z, and the three internal currents are, up to orientation, their pairwise sums. In F5, at an expanded vertex, nonzero external and internal currents demand three distinct group values and no antipodal pair. Consequently one group value must be zero, while the other two occupy the two different nonzero sign classes {±1} and {±2}. This supplies the sharp local obstruction; the exact solver below implements the signed linear forms rather than guessing group assignments.

Every necessary and sufficient nonvanishing condition is now one signed linear disequality in at most 12 scalars. For a selected subset of k labels, the remaining coefficients are identically zero. The search maintains a finite residue domain for each of the 2k variables. For each linear row, if every variable is fixed, the row is tested exactly; if just one remains unfixed, its single forbidden balancing residue is removed; otherwise the row is deferred. Every coefficient of an active row is ±1, so the balancing residue is unique in each tested modulus, including composite modulus 6. Propagation cannot delete a solution; exhaustive branching over every residual value therefore provides a finite decision for the complete domain. Sign-equivalent rows can be deduplicated without changing the condition. The exact counts for k=3 and 4 include zero-valued selected layers, so they count assignments by chosen label slots, not distinct aggregate flows modulo permutation or scale.

### Principal results

| Graph | Expanded vertices | Exact conclusion |
|---|---|---|
| G22 | {1,3,4,5,6,7} | 21 perfect matchings; unique BF cover; 0 of \(\binom63 5^6=312500\) three-slot assignments; 384 successful four-slot assignments; minimum 4 |
| G24 | {0,1,2,3,5,8,9} | minimum 5 |
| T(P10) | all ten vertices | zero successful assignments in complete \(5^{12}\) six-slot domain; nevertheless explicit ordinary NZ5 flow; six-layer solutions over Z/6 and Z/7 |

“Complete domain” refers to exhaustive search with sound pruning, not the misleading claim that all 244,140,625 leaves were separately materialized. All positive layer assignments are rechecked on the actual expanded graph: six perfect matchings, edge multiplicity two, individual support conditions, every vertex conservation equation, and the nonzero total on each edge. The ordinary NZ5 witness is checked independently by constructing triangle currents with a free local scalar t: for outward external vector (a,b,c), take internal oriented values t, −a−t, t−b. At most three residues of F5 are forbidden, so an ordinary NZ5 flow on the base always extends. This proves in particular that the full truncation satisfies both individual projection properties yet fails every complementary-current bound on the six rows.

The complete 1024-subset classification uses the exact 120 automorphisms of P, enumerated by injective adjacency/nonadjacency-preserving vertex maps. The graph P[S] is isomorphic to P[p(S)] under each such automorphism; its unique BF cover is transported (possibly with permuted matching labels and reoriented cycles), so the minimum active count is invariant. The 34 orbits are partitioned by direct bit-mask computation and all orbit representatives are resolved by the exact solver.

| Expanded-vertex count | min 3 | min 4 | min 5 | no witness |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 10 | 0 | 0 | 0 |
| 2 | 45 | 0 | 0 | 0 |
| 3 | 120 | 0 | 0 | 0 |
| 4 | 210 | 0 | 0 | 0 |
| 5 | 252 | 0 | 0 | 0 |
| 6 | 205 | 5 | 0 | 0 |
| 7 | 90 | 20 | 10 | 0 |
| 8 | 15 | 0 | 30 | 0 |
| 9 | 0 | 0 | 10 | 0 |
| 10 | 0 | 0 | 0 | 1 |
| **Total** | **948** | **25** | **50** | **1** |

The sentinel value 7 in the exact bit-mask table and code means **no witness among the six possible labels**, not an attainable minimum of seven.

## 3. Six-gate adjudication

1. **Counterexample survival — failed.** The obstruction is graph-wide, not confined to one preassigned cover: all covers are equivalent under slot permutation.
2. **Native formulation — retained.** The frozen standalone graph, matching, current and budget definitions are unchanged. The contradiction is at universes (0,0), already enough to disprove the intended finite universal assertion.
3. **Sharp calibration — revised.** The Petersen threshold of three still holds, but is not a universal bound. G22 needs exactly four. Even the unrestricted six rows fail on T(P10).
4. **Two-pillar reach — withdrawn as a strategy.** Both implications are valid Lean theorems, but their universal antecedent is false. The graphwise conjunction holds on both counterexamples.
5. **Anti-collapse and firewall — strict pointwise separation.** The mixed constraint is genuinely stronger on T(P10). That does not assert logical independence of the classical conjectures. See the [Phase III comparator record](../round-lxxxiv/firewall.md); no external conjecture enters the negative proof.
6. **Machine audit — refutation.** The [kernel transcript](verification.txt) covers the frozen results and the new proof. The separate Python scan supplies counts, the 24-vertex example, and the full subset classification. The scan is not a Lean premise.

**Portfolio disposition:** no repaired universal law is nominated by moving the goalposts. Retain the rigorous Phase 1–3 theorems and finite/infinite positive model families as an unconditional research contribution. A future architecture would require a genuinely different mechanism addressing the triangle-expansion compatibility obstruction and all earlier cut-interface failures, not merely renaming an unproved weakened assertion.

## 4. Deterministic independent replay

The following standard-library Python program checks all claimed finite quantities from the explicit Petersen graph data. It requires no solver package, internet access, previous source files, random choice, or floating-point approximation.

```python
if not __debug__: raise RuntimeError("Enable assertions")
from itertools import combinations, permutations, product
from collections import Counter
P=tuple(sorted({tuple(sorted(e)) for e in [(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]}))
def pms(E):
 n=1+max(max(e) for e in E);adj=[[] for _ in range(n)]
 for i,(a,b) in enumerate(E):adj[a].append((b,i));adj[b].append((a,i))
 out=[]
 def rec(U,M):
  if not U:out.append(tuple(sorted(M)));return
  a=min(U,key=lambda u:sum(v in U for v,i in adj[u]))
  for b,i in adj[a]:
   if b in U:rec(U-{a,b},M+[i])
 rec(set(range(n)),[])
 return sorted(out)
M=pms(P);assert len(M)==6
def covers(E,M):
 return [C for C in __import__('itertools').combinations_with_replacement(range(len(M)),6) if Counter(e for j in C for e in M[j])==Counter({e:2 for e in range(len(E))})]
assert covers(P,M)==[tuple(range(6))]
def cycles(E,M):
 out=[];groups=[]
 for j,m in enumerate(M):
  adj=[[] for _ in range(10)]
  for e,(a,b) in enumerate(E):
   if e not in m:adj[a].append((b,e));adj[b].append((a,e))
  seen=set()
  for a in range(10):
   if a in seen:continue
   v=a;p=-1;row=[0]*len(E)
   while v not in seen:
    seen.add(v);w,e=next((w,e) for w,e in adj[v] if w!=p);row[e]=1 if v<w else -1;p,v=v,w
   assert v==a;out.append(row);groups.append(j)
 return out,groups
C,G=cycles(P,M);assert G==[i//2 for i in range(12)]
PORTS=[[j for j,e in enumerate(P) if v in e] for v in range(10)]
EXT=[tuple((i,C[i][e]) for i in range(12) if C[i][e]) for e in range(15)]
INT=[]
for v,ports in enumerate(PORTS):
 R=[]
 for a,b in combinations(ports,2):
  row=[]
  for i,c in enumerate(C):
   m=M[G[i]]
   s=0
   if a in m:s=c[b]*(1 if P[b][0]==v else -1)
   elif b in m:s=-c[a]*(1 if P[a][0]==v else -1)
   if s:row.append((i,s))
  R.append(tuple(row))
 INT.append(R)

def solve(S,T,q=5,count=False):
 # All six slot currents represented, each with two independent cycle coefficients.
 I=[i for i in range(12) if G[i] in T];ix={i:j for j,i in enumerate(I)}
 rows=[tuple((ix[i],a) for i,a in r if i in ix) for r in EXT+[r for v in S for r in INT[v]]]
 if any(not r for r in rows):return 0 if count else None
 rows=sorted({tuple((i,a*r[0][1]) for i,a in r) for r in rows})
 n=len(I);cols=[[] for _ in I]
 for j,r in enumerate(rows):
  for i,s in r:cols[i].append(j)
 vals={1<<i:i for i in range(q)};FULL=(1<<q)-1
 def dfs(D,Q):
  while Q:
   r=rows[Q.pop()];j=-1;z=0;multi=False
   for i,s in r:
    d=D[i]
    if d in vals:z+=s*vals[d]
    elif j<0:j=i;sg=s
    else:multi=True;break
   if multi:continue
   if j<0:
    if z%q==0:return 0 if count else None
   else:
    bad=1<<((-z*sg)%q)
    if D[j]&bad:
     D[j]^=bad
     if not D[j]:return 0 if count else None
     if D[j] in vals:Q.extend(cols[j])
  J=[i for i,d in enumerate(D) if d not in vals]
  if not J:
   if count:return 1
   x=[0]*12
   for i,d in zip(I,D):x[i]=vals[d]
   assert all(sum(x[i]*a for i,a in r)%q for r in EXT+[r for v in S for r in INT[v]])
   return x
  j=min(J,key=lambda i:(D[i].bit_count(),-len(cols[i]),i));a=D[j];total=0
  while a:
   d=a&-a;a^=d;D2=D.copy();D2[j]=d;ans=dfs(D2,cols[j].copy())
   if count:total+=ans
   elif ans is not None:return ans
  return total if count else None
 return dfs([FULL]*n,list(range(len(rows))))

def expansion(S):
 S=set(S);vmap={};n=0;E=[];origin=[]
 for v in range(10):
  if v in S:
   for e in PORTS[v]:vmap[v,e]=n;n+=1
  else:
   for e in PORTS[v]:vmap[v,e]=n
   n+=1
 for e,(a,b) in enumerate(P):E.append((vmap[a,e],vmap[b,e]));origin.append(('ext',e))
 for v in sorted(S):
  for j,(a,b) in enumerate(combinations(PORTS[v],2)):
   E.append((vmap[v,a],vmap[v,b]));origin.append(('int',v,j))
 return E,origin,vmap

def liftM(S):
 E,origin,vmap=expansion(S)
 return [tuple(j for j,r in enumerate(origin) if (r[0]=='ext' and r[1] in m) or (r[0]=='int' and all(e not in m for e in list(combinations(PORTS[r[1]],2))[r[2]]))) for m in M]
def verify(S,T,q,x):
 E,origin,_=expansion(S);MM=liftM(S);n=10+2*len(S)
 assert all(sorted(v for e in m for v in E[e])==list(range(n)) for m in MM)
 assert Counter(e for m in MM for e in m)==Counter({e:2 for e in range(len(E))})
 F=[]
 for i in range(6):
  f=[sum(x[j]*s for j,s in (EXT[r[1]] if r[0]=='ext' else INT[r[1]][r[2]]) if G[j]==i)%q for r in origin]
  assert all(f[e]==0 for e in MM[i])
  bal=[0]*n
  for (a,b),z in zip(E,f):bal[a]+=z;bal[b]-=z
  assert all(z%q==0 for z in bal)
  F.append(f)
 assert all(sum(f[e] for f in F)%q for e in range(len(E)))
 assert sum(any(f) for f in F)<=len(T)

def autos():
 A={tuple(sorted(e)) for e in P};out=[]
 def rec(p):
  a=len(p)
  if a==10:out.append(tuple(p));return
  for b in range(10):
   if b not in p and all(((i,a) in A)==(tuple(sorted((p[i],b))) in A) for i in range(a)):rec(p+[b])
 rec([])
 assert len(out)==120
 return out
def orbit(a,U):return {sum(1<<p[i] for i in range(10) if a>>i&1) for p in U}
def minimum(S,q=5):
 # k<3 impossible for any of these class-two graphs, but test k=0,1,2 directly.
 for k in range(7):
  for T in combinations(range(6),k):
   x=solve(S,T,q)
   if x is not None:verify(S,T,q,x);return k,T,x
 return 7,None,None
def main():
 S22={1,3,4,5,6,7};S24={0,1,2,3,5,8,9};A=set(range(10))
 E22,_,_=expansion(S22);MM=pms(E22);print('G22 PM',len(MM),flush=True);assert len(MM)==21
 # Exact BF enumeration via the forced single-external-edge lemma: only lifted PMs can occur.
 def project(m):
  x=tuple(e for e in m if e<15)
  return x if x in M else None
 assert sorted(project(m) for m in MM if project(m) is not None)==M
 assert len(liftM(S22))==6 and all(m in MM for m in liftM(S22))
 assert len(covers(E22,MM))==1
 counts=[sum(solve(S22,T,5,True) for T in combinations(range(6),k)) for k in (3,4)]
 print('G22 k3/k4 counts',counts,flush=True);assert counts==[0,384]
 for S in [S22,S24,A]:
  ans=minimum(S);print('minimum',sorted(S),ans,flush=True)
  assert ans[0]==({6:4,7:5,10:7}[len(S)])
 assert solve(A,tuple(range(6)),5,True)==0
 print('T(P10) 5^12 complete coefficient search: zero feasible assignments',flush=True)
 for q in [6,7]:
  x=solve(A,tuple(range(6)),q);assert x is not None;verify(A,tuple(range(6)),q,x);print('T(P10)',q,x,flush=True)
 # Ordinary NZ5 flow via base NZ5 flow and arbitrary triangle routing.
 k,T,x=minimum(set());assert k==3
 E,origin,_=expansion(A);v=[sum(x[i]*a for i,a in r)%5 for r in EXT]
 f=v.copy()
 for a,ps in enumerate(PORTS):
  g=[v[e]*(1 if P[e][0]==a else -1)%5 for e in ps];t=next(t for t in range(1,5) if (g[0]+t)%5 and (t-g[1])%5)
  f += [t,(-g[0]-t)%5,(t-g[1])%5]
 bal=[0]*30
 for (a,b),z in zip(E,f):bal[a]+=z;bal[b]-=z
 assert all(f) and all(z%5==0 for z in bal);print('T(P10) NZ5',f,flush=True)
 U=autos();allmask={};orbits=[]
 for a in range(1024):
  if a in allmask:continue
  O=orbit(a,U);S={i for i in range(10) if a>>i&1};k,T,x=minimum(S)
  assert all(b not in allmask for b in O)
  allmask.update({b:k for b in O});orbits.append((a,len(O),k))
 assert len(allmask)==1024 and len(orbits)==34
 assert Counter(allmask.values())=={3:948,4:25,5:50,7:1}
 print('orbits',len(orbits),orbits,flush=True)
 print('table',dict(sorted(Counter(allmask.values()).items())),flush=True)
 print('table by size',[(s,dict(sorted(Counter(k for a,k in allmask.items() if a.bit_count()==s).items()))) for s in range(11)],flush=True)
 print('exact minima sequence',''.join(str(allmask[a]) for a in range(1024)),flush=True)
 print('PASS')
if __name__=='__main__':main()
```

### Exact transcript

```text
G22 PM 21
G22 k3/k4 counts [0, 384]
minimum [1, 3, 4, 5, 6, 7] (4, (0, 1, 2, 3), [2, 1, 1, 1, 1, 3, 0, 2, 0, 0, 0, 0])
minimum [0, 1, 2, 3, 5, 8, 9] (5, (0, 1, 2, 3, 4), [0, 1, 2, 1, 0, 1, 4, 0, 0, 2, 0, 0])
minimum [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (7, None, None)
T(P10) 5^12 complete coefficient search: zero feasible assignments
T(P10) 6 [0, 0, 0, 0, 1, 0, 2, 0, 2, 3, 5, 3]
T(P10) 7 [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 3]
T(P10) NZ5 [3, 1, 1, 2, 1, 3, 4, 2, 1, 3, 4, 2, 2, 4, 3, 3, 4, 2, 1, 2, 4, 1, 1, 3, 1, 2, 4, 2, 4, 4, 2, 4, 3, 3, 3, 1, 2, 2, 1, 2, 4, 4, 2, 1, 1]
orbits 34 [(0, 1, 3), (1, 10, 3), (3, 15, 3), (5, 30, 3), (7, 30, 3), (11, 60, 3), (15, 60, 3), (31, 12, 3), (42, 20, 3), (43, 60, 3), (45, 15, 3), (47, 60, 3), (50, 10, 3), (51, 10, 3), (54, 60, 3), (55, 60, 3), (62, 60, 3), (63, 60, 3), (109, 30, 3), (111, 60, 3), (116, 5, 3), (117, 30, 3), (119, 15, 3), (125, 60, 3), (127, 60, 3), (189, 10, 3), (191, 30, 3), (250, 5, 4), (251, 20, 4), (253, 10, 5), (255, 30, 5), (383, 15, 3), (511, 10, 5), (1023, 1, 7)]
table {3: 948, 4: 25, 5: 50, 7: 1}
table by size [(0, {3: 1}), (1, {3: 10}), (2, {3: 45}), (3, {3: 120}), (4, {3: 210}), (5, {3: 252}), (6, {3: 205, 4: 5}), (7, {3: 90, 4: 20, 5: 10}), (8, {3: 15, 5: 30}), (9, {5: 10}), (10, {7: 1})]
exact minima sequence 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333443545333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333434333534353333333333333333333334553345355533333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334343333333333333455333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333335343533333333334535553333333333333333333333333333333333333333333333353333334433333345333333333333333333333333333333333333333333333435333335453333355533333333333433343333333533343335333333333334333533333345335533553333333333343535333334353335353533333333333535353333355533553557
PASS
```
