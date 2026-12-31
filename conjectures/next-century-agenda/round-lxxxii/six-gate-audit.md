# Round LXXXII — Six-Gate Adjudication (Campaign XXVIII Phase 1)

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Outcome C: provisional GO TO PHASE 2, not a claim of proof or promotion.** No universal counterexample to the stated existential law was found. These finite tests cannot establish universal truth or logical independence.

| Gate | Adjudication | Exact boundary |
|---|---|---|
| 1: counterexample survival | Provisional pass | Both source 52-vertex PCC counterexamples, both Blanuša graphs, Flower J5/J7, both Loupekine, Szekeres, both Celmins–Swart and other controls have exact coupled certificates. Fixed-cover failures are not graph-wide refutations. |
| 2: native formulation | Pass | Separate finite edge occurrences, loopless cubic incidence, edge-deletion reachability, native ZMod 5 conservation and exact six-matchings double cover; no bit encoding. |
| 3: sharp calibration | Pass | All Class-1 multigraphs unconditionally have a two-layer certificate, while P10 has exact minimum three. Includes parallel-edge sanity. |
| 4: two-pillar reach | Pass for conditional projections | The very same native witness gives both pillars without CDC/Hadwiger credit. No claim that the two conjectures are logically independent. |
| 5: anti-collapse and firewall | Provisional pass | Exact fixed-cover pair incompatibility (K3,3), exact fixed-selection incompatibility (Flower J5), exact 52-vertex instance separation from PCC. Weighted BF ideas already have direct precedent in Ulyanov. No reverse implication from both universal pillars has been proved or disproved. |
| 6: machine audit | See verification transcript | Only standard kernel dependencies, no forbidden tokens, old module/file locks. |

## Falsification priorities

The sharp candidate is existential over the six-matching cover and over active layers, not universal over preassigned covers. First Szekeres six-cover fails even without the layer limit; another cover succeeds. This is a warning against interpreting the complete span of a fixed six-cover as the entire cycle space. Flower J5 gives a tiny kernel-checked algebraic obstruction (three variables and two mod-sign magnitudes); a second triple of that same cover succeeds. K3,3 refutes the inference that an arbitrary independent flow/cover pair furnishes a coupled witness. The stronger full-component-support property is not silently substituted for the stated law.

The following exact computational dossier is independent of the kernel claims. The embedded standard-library script is the reproducible certificate, not a solver-status assertion. Extract the Python code fence to a file and run it. All data are explicit, and the proof search is finite with no unreported cap hit; no negative verdict is extrapolated beyond the searched fixed cover. Source-graph isomorphism maps are checked by edge-set equality.


## Scope, primary graphs and arithmetic

The law under test is **existential**: there is a six-perfect-matching double cover, together with at most three active `ZMod 5` circulations supported on the matching complements, whose sum is nowhere zero. A fixed-cover failure is not a counterexample to that law. The graph is finite, simple and cubic in every tabulated case, and every single edge deletion is checked to leave it connected. The flow data are in a fixed orientation from smaller to larger vertex label.

Reference: Goedgebeur, Jooken, Máčajová, Mattiolo, Mazzuoccolo and Ulyanov, [arXiv:2608.10028v4, Sections 2.1–3](https://arxiv.org/html/2608.10028v4). The exact graph construction removes adjacent vertices 0 and 5 from the standard Petersen graph to produce an 8-vertex four-pole W, with ordered dangling sites i1,i2,o1,o2=(0,5,3,6) after renumbering the surviving vertices. Two copies of W are linked as in the paper to form the 17-vertex F, with ordered dangling sites r1,r2,b1,b2,g=(0,14,5,11,16). Three copies of F joined cyclically blue-to-red, with three green ports attached to vertex 51, give G52a. Switching the second-to-third blue/red pair gives G52b. The sorted normalized edge-list SHA256 digests are:
- G52a: `0a46bbe5bf3c0243a355348c1ae414eb53e9b107345d70c1945523ac8b19b5a7`;
- G52b: `702d807722c2bf1e0deb751cce81a644a869df2364f8b44615a8305356c9966c`.

Public [House of Graphs API](https://houseofgraphs.org/api/graphs/57278) records 57278 and 57244 independently identify G52a and G52b respectively. The embedded verifier includes original API adjacency and explicit graph isomorphisms, and checks all 78 edges under each map. Szekeres, both Loupekines and both Celmins–Swart graphs use HoG records [1338](https://houseofgraphs.org/graphs/1338), [1215](https://houseofgraphs.org/graphs/1215), [1217](https://houseofgraphs.org/graphs/1217), [968](https://houseofgraphs.org/graphs/968), [970](https://houseofgraphs.org/graphs/970), respectively, with exact adjacency embedded. Flower graphs use the explicit usual claw-cycle construction, and dot2 and dot3 are two Petersen dot products distinguished by distance two or three between the deleted disjoint edges. Explicit source isomorphisms prove dot2 is [Blanuša #2 (HoG2760)](https://houseofgraphs.org/graphs/2760) and dot3 is [Blanuša #1 (HoG19669)](https://houseofgraphs.org/graphs/19669). Additional 26-vertex controls P10·Blanusa1 and P10·Blanusa2 remove edges (0,1) and (2,3) from the tested 18-vertex graph, and attach the Petersen 4-pole. The replay checks their exact edge constructions.

## Exact Petersen-colouring obstruction

There are fifteen target edges and sixty ordered vertex-star assignments (six orderings of each of ten stars). A domain is a subset of target edges; a constraint at every internal multipole vertex is exactly one of these sixty ordered triples. The propagation removes a candidate only if no allowed tuple provides simultaneous support in its three domains. This is sound; recursively branching on every remaining domain value is exhaustive. The W computation visits 1,036 DFS nodes and finds 540 full assignments, with 315 distinct ordered port tuples. Joining two copies via the specified internal edge and central split gives exactly 1,380 ordered five-port tuples of F. Independent direct enumeration on the actual 17 vertices verifies the same relation, with 12,916 nodes and 4,800 complete assignments. Enumerating triples of these relations with the ordered cyclic port constraints proves no Petersen colouring exists for either source graph. The solver never assumes three-edge-colourability instead of Petersen colours.

## Exact currents

A cover witness is checked by counting one incident edge of each matching at every vertex, and twice coverage of every edge. Each complement is a 2-factor, enumerated into connected cycles with an orientation. A cycle coefficient is an integer modulo 5; the contribution on an edge has the signed orientation of that cycle. The independently checked sum obeys Kirchhoff at every vertex and is nonzero on every edge. Gaussian elimination modulo 5 gives the complementary-cycle span rank, which is often strictly smaller than the full cycle-space dimension.

For a fixed triple of selected matching-complement groups, unselected coefficients are set to zero. On each edge the linear modular sum must be nonzero. Domain propagation forbids a single residue only if all other incident coefficients are already singleton; if all are singleton it rejects exactly when the sum is zero. Recursion on all remaining values is exhaustive, so an exhausted DFS gives an exact fixed-triple negative certificate. No implication from fixed-triple UNSAT to graph-wide failure is drawn. The replay uses only Python standard-library integer arithmetic; discovery used SciPy/HiGHS binary MILP, but neither the existence certificates nor exhaustive fixed-cover negatives depend on trusting that solver.

Szekeres is an important red-team warning: the initial six-cover has 12 cycles, rank 12 out of cycle dimension 26, and even the unrestricted six-complement span has no nowhere-zero vector (exact 608 DFS nodes). Its 20 triples fail. There are exactly 1,216 perfect matchings, counted by branching on an unmatched vertex. Diversifying the six-cover objective gives four failing diversified covers before seed 5 gives a positive witness with 14 cycles, span rank 14, and exactly one successful active triple (1,4,5) in zero-based numbering. This refutes the tempting universal quantifier over chosen covers, not the selected existential law.

| Fixed cover | Span rank / cycle dimension | Successful / failed triples (20 each) |
|---|---:|---:|
| K4 | 3/3 | 20/0 |
| Petersen | 6/6 | 20/0 |
| Flower J5 | 11/11 | 14/6 |
| Flower J7 | 11/15 | 8/12 |
| Petersen dot2 | 9/10 | 20/0 |
| Petersen dot3 | 9/10 | 20/0 |
| G52a | 18/27 | 2/18 |
| G52b | 20/27 | 3/17 |
| Loupekine 1 | 11/12 | 17/3 |
| Loupekine 2 | 11/12 | 18/2 |
| Celmins–Swart 1 | 13/14 | 16/4 |
| Celmins–Swart 2 | 12/14 | 4/16 |
| P10·Blanusa1 | 12/14 | 13/7 |
| P10·Blanusa2 | 13/14 | 14/6 |
| Szekeres initial cover | 12/26 | 0/20 |
| Szekeres seed 5 cover | 14/26 | 1/19 |

All 320 fixed-triple decisions are uncapped. Every distinct graph tested has an exact positive witness; no general theorem is implied. G52b's first fixed cover also has no solution with one common coefficient magnitude per complement and independent signs of its cycle orientations (35,736 exact DFS nodes). This is a boundary to that stronger fixed-cover condition only. Requiring every cycle in each selected complement to have a nonzero coefficient fails on all twenty triples for G52b, Celmins–Swart 2, and the positive Szekeres cover; the original law explicitly allows zero coefficients. The optional stronger diagnostic is separately replayed as another complete 320 fixed-triple tests and is not a replacement axiom.

## Standalone reproducibility code

Save the following as `replay.py` and run `python3 replay.py`. No network access or numerical solver is needed. The graphs and matching/flow certificates are embedded. All negative assertions are checked by exhaustive finite search, not inferred from a heuristic solver timeout.

```python
#!/usr/bin/env python3
# Standalone standard-library exact certificate replay. No network, SciPy, SAT oracle.
# Source: https://arxiv.org/html/2608.10028v4 Sections 2.1–3;
# House of Graphs adjacency records: https://houseofgraphs.org/api/graphs/{id}.
from itertools import combinations,permutations,product
from collections import Counter,defaultdict,deque
import hashlib,json,random,time
def norm(E):return tuple(sorted(tuple(sorted(e)) for e in E))
def petersen():
    return norm([(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])
P=petersen()
def W():
    vs=[i for i in range(10) if i not in (0,5)];m={x:i for i,x in enumerate(vs)}
    return norm([(m[a],m[b]) for a,b in P if a in m and b in m]),[m[x] for x in (1,7,4,8)]
WE,WP=W() # ordered i1,i2,o1,o2
def F():
    E=list(WE)+[(a+8,b+8) for a,b in WE]
    i1,i2,o1,o2=WP
    E += [(o2,i1+8),(o1,16),(16,i2+8)]
    return norm(E),[i1,o2+8,i2,o1+8,16] # red1,red2,blue1,blue2,green
FE,FP=F()
def G52(switch):
    E=[(a+17*i,b+17*i) for i in range(3) for a,b in FE]
    for i in range(3):
        j=(i+1)%3
        S=[0,1]
        if switch and i==1:S.reverse()
        E += [(17*i+FP[2+k],17*j+FP[S[k]]) for k in range(2)]
        E += [(17*i+FP[4],51)]
    return norm(E)
def flower(n):
    E=[]
    for i in range(n):
        E += [(4*i,4*i+j) for j in (1,2,3)]
        E.append((4*i+1,4*((i+1)%n)+1))
        if i<n-1:E += [(4*i+2,4*(i+1)+2),(4*i+3,4*(i+1)+3)]
        else:E += [(4*i+2,3),(4*i+3,2)]
    return norm(E)
def dot(P2_pair):
    # dot product of two copies of Petersen, W on left
    E=list(WE)+[(a+8,b+8) for a,b in P if (a,b) not in P2_pair]
    a,b=P2_pair[0];c,d=P2_pair[1]
    E += [(WP[0],a+8),(WP[2],b+8),(WP[1],c+8),(WP[3],d+8)]
    return norm(E)
def graphcheck(E):
    n=max(max(e) for e in E)+1
    assert len(E)==len(set(E)) and all(a<b for a,b in E)
    adj=[set() for _ in range(n)]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    assert all(len(a)==3 for a in adj)
    def reach(skip=None):
        seen={0};Q=[0]
        for a in Q:
            for b in adj[a]:
                if tuple(sorted((a,b)))!=skip and b not in seen:seen.add(b);Q.append(b)
        return len(seen)
    assert reach()==n and all(reach(e)==n for e in E)
    # girth via shortest path after deleting edge
    girth=n+1
    for a,b in E:
        q=[a];dist={a:0}
        for x in q:
            for y in adj[x]:
                if tuple(sorted((x,y)))==(a,b) or y in dist:continue
                dist[y]=dist[x]+1;q.append(y)
        girth=min(girth,dist[b]+1)
    return n,girth
def graph_digest(E):
    return hashlib.sha256(''.join(f'{a} {b}\n' for a,b in E).encode()).hexdigest()
def pstar():
    return [tuple(i for i,e in enumerate(P) if v in e) for v in range(10)]
STARS=pstar(); allowed=[tuple(a) for star in STARS for a in permutations(star)]
# For a multipole port variable indices m..m+len(ports)-1 are incident on listed vertices.
# Enumerate all exact edge-color domains using arc consistency and exhaustive branching.
def multipole(E,ports):
    n=max(max(e) for e in E)+1
    m=len(E);N=m+len(ports)
    incidence=[[i for i,e in enumerate(E) if v in e]+[m+i for i,x in enumerate(ports) if x==v] for v in range(n)]
    assert all(len(x)==3 for x in incidence)
    incident=[[] for _ in range(N)]
    for v,row in enumerate(incidence):
        for x in row:incident[x].append(v)
    frames=[];nodes=0;solutions=0;result=set()
    # all star permutations as 15-bit singleton masks
    A=[tuple(1<<k for k in a) for a in allowed]
    def prop(D,Q):
        Q=deque(Q); inQ=set(Q)
        while Q:
            v=Q.popleft();inQ.remove(v);js=incidence[v]
            dom=[D[j] for j in js];sup=[0,0,0]
            for a in A:
                if all(a[t]&dom[t] for t in range(3)):
                    for t in range(3):sup[t]|=a[t]
            if not all(sup):return False
            for j,s in zip(js,sup):
                if s!=D[j]:
                    D[j]=s
                    for w in incident[j]:
                        if w not in inQ and w!=v:inQ.add(w);Q.append(w)
        return True
    def dfs(D,change):
        nonlocal nodes,solutions
        nodes+=1
        if not prop(D,change):return
        unk=[j for j,d in enumerate(D) if d.bit_count()>1]
        if not unk:
            solutions+=1;result.add(tuple(D[m+i].bit_length()-1 for i in range(len(ports))))
            return
        j=min(unk,key=lambda j:(D[j].bit_count(),-len(incident[j]),j))
        vals=D[j]
        while vals:
            bit=vals&-vals;vals^=bit;D2=D.copy();D2[j]=bit;dfs(D2,incident[j])
    dfs([(1<<15)-1]*N,range(n))
    return result,nodes,solutions
def F_relation(Wr):
    by=defaultdict(list)
    for i1,i2,o1,o2 in Wr:by[i1].append((i1,i2,o1,o2))
    starThird={}
    for a,b,c in allowed:starThird[a,b]=c
    result=set()
    for i1t,i2t,o1t,o2t in Wr:
        for i1b,i2b,o1b,o2b in by[o2t]:
            green=starThird.get((o1t,i2b))
            if green is not None:result.add((i1t,o2b,i2t,o1b,green))
    return result
def test_G52_pcolor(FR,switch):
    # relations on ordered red and blue pairs; exactly source's gluing.
    by=defaultdict(list)
    for r1,r2,b1,b2,g in FR:by[(r1,r2)].append((b1,b2,g))
    greenStar=set(allowed);count=0;matches=0
    for r1,r2,b1,b2,g in FR:
        for b1b,b2b,gb in by[(b1,b2)]:
            R=(b2b,b1b) if switch else (b1b,b2b)
            for b1c,b2c,gc in by[R]:
                if (b1c,b2c)==(r1,r2):
                    count+=1
                    if (g,gb,gc) in greenStar:matches+=1
    return count,matches
def cycle_vectors(E,C):
    n=max(max(e) for e in E)+1;m=len(E)
    cycles=[];groups=[];cycle_vertices=[]
    for j,M in enumerate(C):
        adj=[[] for _ in range(n)]
        for e,(a,b) in enumerate(E):
            if e not in M:adj[a].append((b,e));adj[b].append((a,e))
        assert all(len(a)==2 for a in adj)
        seen=set()
        for a in range(n):
            if a in seen:continue
            v=a;prev=-1;path=[];vec=[0]*m
            while v not in seen:
                seen.add(v);path.append(v)
                w,e=next((w,e) for w,e in adj[v] if w!=prev)
                vec[e]=1 if v<w else -1
                prev,v=v,w
            assert v==a
            cycles.append(vec);groups.append(j);cycle_vertices.append(path)
    return cycles,groups,cycle_vertices
def rank5(A):
    A=[list(map(lambda x:x%5,a)) for a in A];r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r];u=pow(A[r][j],-1,5);A[r]=[x*u%5 for x in A[r]]
        for i in range(r+1,len(A)):
            u=A[i][j];A[i]=[(x-u*y)%5 for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r
def solve_flow(E,cycles,groups,common=False,max_nodes=1000000,active=None,full=False):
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
    x=dfs([set(range(1,5) if full else range(5)) if active is None or groups[i] in active else {0} for i in range(k)])
    return x,nodes,'capped' if capped else ('exhaustive witness' if x is not None else 'exhaustive UNSAT')
def verify_flow(E,cycles,groups,x,common):
    f=[sum(c[j]*z for c,z in zip(cycles,x))%5 for j in range(len(E))]
    assert all(f)
    bal=[0]*(max(max(e) for e in E)+1)
    for (a,b),z in zip(E,f):bal[a]+=z;bal[b]-=z
    assert all(z%5==0 for z in bal)
    if common:assert all(len({min(x[i],5-x[i]) for i,g in enumerate(groups) if g==j})==1 for j in range(6))
    return f

DATA={'K4': {'edges': [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]], 'matchings': [[0, 5], [0, 5], [1, 4], [1, 4], [2, 3], [2, 3]], 'span_rank': 3, 'cycle_dimension': 3, 'cycles': [[0, 2, 1, 3], [0, 2, 1, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 3, 2], [0, 1, 3, 2]], 'first_witness': {'triple': [0, 1, 2], 'x': [3, 1, 2, 0, 0, 0], 'flow': [2, 4, 4, 3, 4, 2], 'nodes': 0}, 'expected_triples': 20, 'common_unsat': False, 'span_unsat': False}, 'Petersen': {'edges': [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], 'matchings': [[0, 6, 7, 11, 13], [0, 5, 9, 10, 12], [1, 3, 8, 10, 13], [1, 4, 5, 11, 14], [2, 4, 6, 8, 9], [2, 3, 7, 12, 14]], 'span_rank': 6, 'cycle_dimension': 6, 'cycles': [[0, 4, 9, 7, 5], [1, 2, 3, 8, 6], [0, 4, 3, 8, 5], [1, 2, 7, 9, 6], [0, 1, 6, 8, 5], [2, 3, 4, 9, 7], [0, 1, 2, 7, 5], [3, 4, 9, 6, 8], [0, 1, 2, 3, 4], [5, 7, 9, 6, 8], [0, 1, 6, 9, 4], [2, 3, 8, 5, 7]], 'first_witness': {'triple': [0, 1, 2], 'x': [3, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0], 'flow': [2, 2, 1, 1, 1, 4, 2, 2, 2, 4, 2, 4, 4, 2, 4], 'nodes': 0}, 'expected_triples': 20, 'common_unsat': False, 'span_unsat': False}, 'flower5': {'edges': [[0, 1], [0, 2], [0, 3], [1, 5], [1, 17], [2, 6], [2, 19], [3, 7], [3, 18], [4, 5], [4, 6], [4, 7], [5, 9], [6, 10], [7, 11], [8, 9], [8, 10], [8, 11], [9, 13], [10, 14], [11, 15], [12, 13], [12, 14], [12, 15], [13, 17], [14, 18], [15, 19], [16, 17], [16, 18], [16, 19]], 'matchings': [[0, 5, 8, 11, 12, 17, 19, 23, 24, 29], [0, 6, 7, 9, 13, 15, 20, 21, 25, 27], [1, 4, 7, 9, 13, 17, 18, 22, 26, 28], [1, 3, 8, 10, 14, 16, 18, 22, 26, 27], [2, 3, 6, 10, 14, 15, 19, 23, 24, 28], [2, 4, 5, 11, 12, 16, 20, 21, 25, 29]], 'span_rank': 11, 'cycle_dimension': 11, 'cycles': [[0, 2, 19, 15, 11, 7, 3], [1, 5, 4, 6, 10, 8, 9, 13, 12, 14, 18, 16, 17], [0, 2, 6, 4, 7, 11, 8, 10, 14, 12, 15, 19, 16, 18, 3], [1, 5, 9, 13, 17], [0, 1, 5, 9, 8, 10, 14, 18, 3], [2, 6, 4, 7, 11, 15, 12, 13, 17, 16, 19], [0, 1, 17, 13, 12, 15, 11, 8, 9, 5, 4, 7, 3], [2, 6, 10, 14, 18, 16, 19], [0, 1, 17, 16, 19, 15, 11, 8, 10, 6, 2], [3, 7, 4, 5, 9, 13, 12, 14, 18], [0, 1, 5, 4, 6, 10, 14, 12, 15, 19, 2], [3, 7, 11, 8, 9, 13, 17, 16, 18]], 'first_witness': {'triple': [0, 1, 2], 'x': [3, 2, 4, 2, 4, 0, 0, 0, 0, 0, 0, 0], 'flow': [4, 2, 4, 3, 1, 4, 3, 2, 2, 3, 3, 4, 1, 2, 1, 3, 1, 1, 4, 3, 2, 3, 3, 4, 2, 1, 1, 2, 2, 1], 'nodes': 0}, 'expected_triples': 14, 'common_unsat': False, 'span_unsat': False}, 'flower7': {'edges': [[0, 1], [0, 2], [0, 3], [1, 5], [1, 25], [2, 6], [2, 27], [3, 7], [3, 26], [4, 5], [4, 6], [4, 7], [5, 9], [6, 10], [7, 11], [8, 9], [8, 10], [8, 11], [9, 13], [10, 14], [11, 15], [12, 13], [12, 14], [12, 15], [13, 17], [14, 18], [15, 19], [16, 17], [16, 18], [16, 19], [17, 21], [18, 22], [19, 23], [20, 21], [20, 22], [20, 23], [21, 25], [22, 26], [23, 27], [24, 25], [24, 26], [24, 27]], 'matchings': [[0, 5, 8, 11, 12, 16, 20, 22, 24, 28, 32, 34, 36, 41], [0, 6, 7, 9, 13, 15, 20, 21, 25, 27, 32, 33, 37, 39], [1, 3, 8, 10, 14, 16, 18, 23, 25, 29, 30, 34, 38, 39], [1, 4, 7, 9, 13, 17, 18, 22, 26, 28, 30, 35, 37, 41], [2, 4, 5, 11, 12, 17, 19, 23, 24, 29, 31, 33, 38, 40], [2, 3, 6, 10, 14, 15, 19, 21, 26, 27, 31, 35, 36, 40]], 'span_rank': 11, 'cycle_dimension': 15, 'cycles': [[0, 2, 27, 23, 20, 21, 17, 16, 19, 15, 12, 13, 9, 8, 11, 7, 3], [1, 5, 4, 6, 10, 14, 18, 22, 26, 24, 25], [0, 2, 6, 4, 7, 11, 8, 10, 14, 12, 15, 19, 16, 18, 22, 20, 23, 27, 24, 26, 3], [1, 5, 9, 13, 17, 21, 25], [0, 1, 25, 21, 20, 23, 19, 15, 11, 8, 9, 5, 4, 7, 3], [2, 6, 10, 14, 12, 13, 17, 16, 18, 22, 26, 24, 27], [0, 1, 5, 9, 8, 10, 14, 18, 22, 20, 21, 25, 24, 26, 3], [2, 6, 4, 7, 11, 15, 12, 13, 17, 16, 19, 23, 27], [0, 1, 5, 4, 6, 10, 8, 9, 13, 12, 14, 18, 16, 17, 21, 25, 24, 27, 2], [3, 7, 11, 15, 19, 23, 20, 22, 26], [0, 1, 25, 24, 27, 23, 19, 16, 18, 14, 12, 15, 11, 8, 10, 6, 2], [3, 7, 4, 5, 9, 13, 17, 21, 20, 22, 26]], 'first_witness': {'triple': [0, 1, 2], 'x': [0, 4, 1, 4, 2, 3, 0, 0, 0, 0, 0, 0], 'flow': [2, 1, 2, 3, 4, 4, 2, 3, 4, 4, 3, 3, 2, 2, 1, 2, 1, 2, 4, 3, 3, 3, 1, 1, 2, 4, 4, 2, 4, 4, 4, 3, 3, 3, 4, 3, 2, 2, 1, 4, 4, 2], 'nodes': 6}, 'expected_triples': 8, 'common_unsat': False, 'span_unsat': False}, 'dot2': {'edges': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 13], [9, 10], [9, 14], [10, 15], [11, 12], [11, 16], [12, 17], [13, 15], [13, 16], [14, 16], [14, 17], [15, 17]], 'matchings': [[0, 5, 9, 11, 15, 17, 18, 20, 21], [0, 5, 10, 12, 13, 14, 17, 23, 26], [1, 4, 6, 7, 14, 16, 20, 22, 25], [1, 4, 6, 7, 15, 16, 19, 24, 26], [2, 3, 8, 10, 12, 13, 21, 22, 24], [2, 3, 8, 9, 11, 18, 19, 23, 25]], 'span_rank': 9, 'cycle_dimension': 10, 'cycles': [[0, 4, 7, 3, 9, 10, 5, 1, 2, 6, 11, 12, 8], [13, 15, 17, 14, 16], [0, 4, 6, 2, 1, 5, 7, 3, 9, 10, 15, 13, 8], [11, 12, 17, 14, 16], [0, 1, 2, 3, 9, 14, 16, 13, 8], [4, 6, 11, 12, 17, 15, 10, 5, 7], [0, 1, 2, 3, 9, 14, 17, 12, 8], [4, 6, 11, 16, 13, 15, 10, 5, 7], [0, 1, 5, 7, 3, 2, 6, 4], [8, 12, 11, 16, 13], [9, 10, 15, 17, 14], [0, 1, 5, 10, 9, 14, 16, 11, 6, 2, 3, 7, 4], [8, 12, 17, 15, 13]], 'first_witness': {'triple': [0, 1, 2], 'x': [2, 2, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0], 'flow': [1, 3, 1, 2, 4, 1, 1, 2, 4, 1, 2, 1, 3, 2, 3, 3, 3, 1, 1, 1, 1, 4, 1, 2, 2, 4, 2], 'nodes': 0}, 'expected_triples': 20, 'common_unsat': False, 'span_unsat': False}, 'dot3': {'edges': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 11], [6, 16], [8, 12], [8, 13], [9, 10], [9, 14], [10, 11], [10, 15], [11, 12], [12, 17], [13, 15], [13, 16], [14, 16], [14, 17], [15, 17]], 'matchings': [[0, 5, 9, 11, 15, 16, 20, 24, 26], [0, 6, 8, 10, 12, 14, 19, 23, 25], [1, 4, 6, 7, 15, 16, 20, 24, 26], [1, 3, 8, 11, 13, 14, 18, 22, 25], [2, 3, 7, 9, 12, 17, 19, 21, 23], [2, 4, 5, 10, 13, 17, 18, 21, 22]], 'span_rank': 9, 'cycle_dimension': 10, 'cycles': [[0, 4, 7, 3, 9, 14, 17, 12, 8], [1, 2, 6, 16, 13, 15, 10, 11, 5], [0, 4, 6, 16, 14, 9, 10, 11, 12, 17, 15, 13, 8], [1, 2, 3, 7, 5], [0, 1, 2, 3, 9, 14, 17, 12, 8], [4, 6, 16, 13, 15, 10, 11, 5, 7], [0, 1, 5, 11, 12, 17, 15, 10, 9, 14, 16, 13, 8], [2, 3, 7, 4, 6], [0, 1, 5, 7, 4], [2, 3, 9, 10, 11, 12, 8, 13, 15, 17, 14, 16, 6], [0, 1, 2, 6, 4], [3, 7, 5, 11, 12, 8, 13, 16, 14, 17, 15, 10, 9]], 'first_witness': {'triple': [0, 1, 2], 'x': [3, 2, 1, 2, 4, 1, 0, 0, 0, 0, 0, 0], 'flow': [4, 4, 2, 3, 1, 1, 2, 4, 2, 2, 2, 4, 2, 4, 3, 4, 1, 1, 4, 2, 1, 4, 2, 2, 4, 2, 4], 'nodes': 0}, 'expected_triples': 20, 'common_unsat': False, 'span_unsat': False}, 'G52a': {'edges': [[0, 1], [0, 4], [0, 39], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 16], [4, 6], [4, 7], [5, 7], [5, 17], [6, 8], [8, 9], [8, 12], [9, 10], [9, 13], [10, 11], [10, 14], [11, 15], [11, 31], [12, 14], [12, 15], [13, 15], [13, 16], [14, 45], [16, 51], [17, 18], [17, 21], [18, 19], [18, 22], [19, 20], [19, 23], [20, 24], [20, 33], [21, 23], [21, 24], [22, 24], [22, 34], [23, 25], [25, 26], [25, 29], [26, 27], [26, 30], [27, 28], [27, 31], [28, 32], [28, 48], [29, 31], [29, 32], [30, 32], [30, 33], [33, 51], [34, 35], [34, 38], [35, 36], [35, 39], [36, 37], [36, 40], [37, 41], [37, 50], [38, 40], [38, 41], [39, 41], [40, 42], [42, 43], [42, 46], [43, 44], [43, 47], [44, 45], [44, 48], [45, 49], [46, 48], [46, 49], [47, 49], [47, 50], [50, 51]], 'matchings': [[0, 5, 9, 11, 14, 18, 22, 24, 27, 28, 32, 36, 38, 41, 46, 48, 50, 52, 54, 58, 62, 64, 67, 68, 72, 76], [0, 5, 9, 11, 14, 19, 21, 23, 25, 29, 31, 33, 34, 42, 43, 47, 52, 55, 57, 59, 60, 66, 70, 73, 75, 77], [1, 3, 7, 12, 13, 16, 20, 22, 25, 31, 33, 35, 37, 42, 44, 46, 47, 54, 58, 62, 64, 67, 69, 71, 72, 77], [1, 3, 7, 12, 13, 17, 18, 23, 26, 27, 30, 35, 36, 38, 41, 45, 49, 51, 55, 57, 59, 60, 66, 71, 74, 76], [2, 4, 6, 8, 10, 15, 17, 19, 20, 29, 30, 34, 39, 40, 43, 48, 49, 51, 53, 56, 61, 63, 65, 69, 70, 74], [2, 4, 6, 8, 10, 15, 16, 21, 24, 26, 28, 32, 37, 39, 40, 44, 45, 50, 53, 56, 61, 63, 65, 68, 73, 75]], 'span_rank': 18, 'cycle_dimension': 27, 'cycles': [[0, 4, 7, 3, 16, 13, 9, 10, 14, 45, 44, 48, 46, 49, 47, 43, 42, 40, 36, 35, 39], [1, 2, 6, 8, 12, 15, 11, 31, 29, 25, 23, 19, 18, 22, 34, 38, 41, 37, 50, 51, 33, 20, 24, 21, 17, 5], [26, 27, 28, 32, 30], [0, 4, 7, 3, 16, 51, 33, 20, 19, 18, 17, 5, 1, 2, 6, 8, 12, 14, 45, 49, 46, 42, 40, 38, 41, 39], [9, 10, 11, 15, 13], [21, 23, 25, 26, 30, 32, 29, 31, 27, 28, 48, 44, 43, 47, 50, 37, 36, 35, 34, 22, 24], [0, 1, 5, 7, 4, 6, 2, 3, 16, 51, 33, 30, 32, 29, 31, 11, 10, 14, 45, 44, 43, 42, 40, 36, 35, 39], [8, 9, 13, 15, 12], [17, 18, 19, 20, 24, 22, 34, 38, 41, 37, 50, 47, 49, 46, 48, 28, 27, 26, 25, 23, 21], [0, 1, 5, 7, 4, 6, 2, 3, 16, 13, 15, 11, 31, 27, 26, 30, 33, 51, 50, 37, 36, 35, 34, 22, 18, 17, 21, 24, 20, 19, 23, 25, 29, 32, 28, 48, 46, 42, 40, 38, 41, 39], [8, 9, 10, 14, 12], [43, 44, 45, 49, 47], [0, 1, 2, 3, 7, 5, 17, 18, 22, 24, 21, 23, 19, 20, 33, 30, 26, 25, 29, 32, 28, 27, 31, 11, 10, 9, 8, 6, 4], [12, 14, 45, 49, 47, 50, 51, 16, 13, 15], [34, 35, 39, 41, 37, 36, 40, 38], [42, 43, 44, 48, 46], [0, 1, 2, 3, 7, 5, 17, 21, 23, 19, 18, 22, 24, 20, 33, 30, 32, 28, 48, 44, 45, 49, 46, 42, 43, 47, 50, 51, 16, 13, 9, 8, 6, 4], [10, 11, 15, 12, 14], [25, 26, 27, 31, 29], [34, 35, 39, 41, 37, 36, 40, 38]], 'first_witness': {'triple': [0, 1, 2], 'x': [3, 1, 3, 3, 0, 1, 3, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 'flow': [3, 1, 1, 4, 4, 3, 1, 4, 4, 3, 3, 3, 1, 4, 2, 2, 3, 4, 2, 1, 4, 3, 3, 4, 2, 2, 4, 1, 4, 2, 3, 1, 4, 4, 3, 1, 4, 3, 4, 2, 3, 4, 4, 1, 3, 2, 4, 3, 4, 3, 1, 1, 2, 3, 4, 3, 3, 1, 4, 4, 2, 2, 2, 1, 2, 1, 4, 2, 1, 3, 4, 2, 3, 4, 3, 4, 4, 1], 'nodes': 6}, 'expected_triples': 2, 'common_unsat': False, 'span_unsat': False}, 'G52b': {'edges': [[0, 1], [0, 4], [0, 39], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 16], [4, 6], [4, 7], [5, 7], [5, 17], [6, 8], [8, 9], [8, 12], [9, 10], [9, 13], [10, 11], [10, 14], [11, 15], [11, 31], [12, 14], [12, 15], [13, 15], [13, 16], [14, 45], [16, 51], [17, 18], [17, 21], [18, 19], [18, 22], [19, 20], [19, 23], [20, 24], [20, 33], [21, 23], [21, 24], [22, 24], [22, 48], [23, 25], [25, 26], [25, 29], [26, 27], [26, 30], [27, 28], [27, 31], [28, 32], [28, 34], [29, 31], [29, 32], [30, 32], [30, 33], [33, 51], [34, 35], [34, 38], [35, 36], [35, 39], [36, 37], [36, 40], [37, 41], [37, 50], [38, 40], [38, 41], [39, 41], [40, 42], [42, 43], [42, 46], [43, 44], [43, 47], [44, 45], [44, 48], [45, 49], [46, 48], [46, 49], [47, 49], [47, 50], [50, 51]], 'matchings': [[0, 6, 8, 10, 12, 14, 18, 22, 24, 31, 32, 37, 40, 43, 48, 49, 51, 53, 57, 58, 63, 65, 68, 72, 73, 76], [0, 5, 9, 11, 14, 18, 23, 25, 26, 29, 31, 33, 34, 41, 45, 49, 51, 53, 55, 56, 61, 64, 65, 69, 71, 74], [1, 4, 6, 7, 15, 16, 20, 25, 26, 28, 33, 35, 37, 39, 42, 44, 46, 47, 55, 57, 59, 60, 67, 68, 75, 77], [1, 3, 7, 12, 13, 16, 21, 22, 24, 27, 30, 34, 36, 39, 42, 43, 47, 52, 54, 58, 62, 64, 66, 70, 74, 76], [2, 3, 8, 9, 11, 15, 17, 19, 20, 28, 32, 36, 38, 41, 46, 48, 50, 52, 56, 60, 62, 67, 69, 71, 72, 77], [2, 4, 5, 10, 13, 17, 19, 21, 23, 27, 29, 30, 35, 38, 40, 44, 45, 50, 54, 59, 61, 63, 66, 70, 73, 75]], 'span_rank': 20, 'cycle_dimension': 27, 'cycles': [[0, 4, 6, 8, 12, 15, 11, 31, 27, 28, 32, 29, 25, 26, 30, 33, 20, 24, 22, 48, 44, 45, 14, 10, 9, 13, 16, 51, 50, 37, 41, 39], [1, 2, 3, 7, 5], [17, 18, 19, 23, 21], [34, 35, 36, 40, 38], [42, 43, 47, 49, 46], [0, 4, 7, 3, 16, 51, 50, 47, 49, 45, 44, 43, 42, 46, 48, 22, 24, 21, 23, 25, 29, 32, 28, 34, 35, 39], [1, 2, 6, 8, 12, 14, 10, 9, 13, 15, 11, 31, 27, 26, 30, 33, 20, 19, 18, 17, 5], [36, 37, 41, 38, 40], [0, 1, 2, 3, 16, 51, 33, 30, 32, 29, 31, 11, 10, 14, 12, 15, 13, 9, 8, 6, 4, 7, 5, 17, 21, 23, 25, 26, 27, 28, 34, 35, 36, 37, 50, 47, 43, 42, 40, 38, 41, 39], [18, 19, 20, 24, 22], [44, 45, 49, 46, 48], [0, 1, 5, 7, 4, 6, 2, 3, 16, 13, 9, 8, 12, 15, 11, 10, 14, 45, 49, 47, 43, 44, 48, 46, 42, 40, 36, 35, 39], [17, 18, 22, 24, 21], [19, 20, 33, 51, 50, 37, 41, 38, 34, 28, 27, 31, 29, 32, 30, 26, 25, 23], [0, 1, 5, 17, 21, 24, 20, 33, 51, 16, 13, 15, 12, 14, 45, 44, 43, 42, 40, 36, 37, 50, 47, 49, 46, 48, 22, 18, 19, 23, 25, 29, 31, 11, 10, 9, 8, 6, 2, 3, 7, 4], [26, 27, 28, 32, 30], [34, 35, 39, 41, 38], [0, 1, 2, 6, 4], [3, 7, 5, 17, 18, 22, 48, 44, 43, 47, 50, 51, 33, 30, 32, 28, 34, 38, 40, 42, 46, 49, 45, 14, 12, 8, 9, 10, 11, 15, 13, 16], [19, 20, 24, 21, 23], [25, 26, 27, 31, 29], [35, 36, 37, 41, 39]], 'first_witness': {'triple': [0, 1, 2], 'x': [2, 0, 3, 1, 0, 1, 2, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 'flow': [1, 3, 1, 3, 3, 1, 2, 4, 2, 1, 2, 4, 4, 3, 4, 4, 1, 3, 4, 2, 1, 3, 1, 3, 1, 2, 3, 4, 1, 3, 2, 4, 4, 3, 3, 1, 4, 4, 3, 1, 2, 3, 4, 4, 4, 3, 1, 1, 2, 1, 3, 1, 3, 4, 3, 4, 2, 1, 1, 1, 2, 4, 3, 1, 2, 4, 3, 1, 4, 4, 3, 1, 1, 3, 3, 1, 3, 2], 'nodes': 6}, 'expected_triples': 3, 'common_unsat': True, 'span_unsat': False}, 'Loupekine1': {'edges': [[0, 1], [0, 2], [0, 3], [1, 16], [1, 21], [2, 18], [2, 20], [3, 17], [3, 19], [4, 10], [4, 12], [4, 14], [5, 11], [5, 13], [5, 15], [6, 9], [6, 12], [6, 15], [7, 8], [7, 13], [7, 14], [8, 10], [8, 16], [9, 11], [9, 16], [10, 17], [11, 18], [12, 18], [13, 17], [14, 20], [15, 19], [19, 21], [20, 21]], 'matchings': [[0, 5, 8, 9, 14, 16, 20, 22, 23, 28, 32], [0, 5, 7, 11, 12, 16, 19, 21, 24, 30, 32], [1, 4, 8, 10, 13, 17, 18, 24, 25, 26, 29], [1, 3, 7, 9, 13, 17, 18, 23, 27, 29, 31], [2, 4, 6, 11, 12, 15, 19, 22, 25, 27, 30], [2, 3, 6, 10, 14, 15, 20, 21, 26, 28, 31]], 'span_rank': 11, 'cycle_dimension': 12, 'cycles': [[0, 2, 20, 14, 4, 12, 18, 11, 5, 13, 7, 8, 10, 17, 3], [1, 16, 9, 6, 15, 19, 21], [0, 2, 20, 14, 7, 8, 16, 1, 21, 19, 3], [4, 10, 17, 13, 5, 15, 6, 9, 11, 18, 12], [0, 1, 16, 8, 10, 4, 14, 7, 13, 17, 3], [2, 18, 12, 6, 9, 11, 5, 15, 19, 21, 20], [0, 1, 21, 20, 2, 18, 11, 5, 15, 19, 3], [4, 12, 6, 9, 16, 8, 10, 17, 13, 7, 14], [0, 1, 16, 9, 11, 18, 2], [3, 17, 13, 5, 15, 6, 12, 4, 10, 8, 7, 14, 20, 21, 19], [0, 1, 21, 20, 14, 4, 10, 17, 3, 19, 15, 6, 12, 18, 2], [5, 11, 9, 16, 8, 7, 13]], 'first_witness': {'triple': [0, 1, 2], 'x': [0, 1, 3, 3, 4, 1, 0, 0, 0, 0, 0, 0], 'flow': [4, 3, 3, 2, 2, 1, 2, 1, 2, 4, 2, 4, 4, 2, 4, 3, 4, 3, 3, 4, 3, 4, 4, 4, 4, 3, 3, 1, 1, 2, 2, 4, 4], 'nodes': 0}, 'expected_triples': 17, 'common_unsat': False, 'span_unsat': False}, 'Loupekine2': {'edges': [[0, 1], [0, 2], [0, 3], [1, 16], [1, 21], [2, 18], [2, 20], [3, 17], [3, 19], [4, 8], [4, 10], [4, 14], [5, 9], [5, 11], [5, 15], [6, 7], [6, 12], [6, 15], [7, 13], [7, 14], [8, 13], [8, 16], [9, 12], [9, 16], [10, 11], [10, 17], [11, 18], [12, 18], [13, 17], [14, 20], [15, 19], [19, 21], [20, 21]], 'matchings': [[0, 5, 8, 9, 14, 16, 19, 23, 24, 28, 32], [0, 5, 7, 10, 13, 17, 18, 21, 22, 29, 31], [1, 4, 8, 9, 13, 17, 18, 23, 25, 27, 29], [1, 3, 7, 10, 12, 16, 19, 20, 26, 30, 32], [2, 3, 6, 11, 14, 15, 20, 22, 25, 26, 31], [2, 4, 6, 11, 12, 15, 21, 24, 27, 28, 30]], 'span_rank': 11, 'cycle_dimension': 12, 'cycles': [[0, 2, 20, 14, 4, 10, 17, 3], [1, 16, 8, 13, 7, 6, 15, 19, 21], [5, 9, 12, 18, 11], [0, 2, 20, 21, 1, 16, 9, 5, 15, 19, 3], [4, 8, 13, 17, 10, 11, 18, 12, 6, 7, 14], [0, 1, 16, 8, 13, 17, 3], [2, 18, 11, 10, 4, 14, 7, 6, 12, 9, 5, 15, 19, 21, 20], [0, 1, 21, 19, 3], [2, 18, 12, 9, 16, 8, 4, 14, 20], [5, 11, 10, 17, 13, 7, 6, 15], [0, 1, 21, 20, 14, 7, 13, 17, 3, 19, 15, 6, 12, 18, 2], [4, 8, 16, 9, 5, 11, 10], [0, 1, 16, 9, 12, 6, 15, 5, 11, 18, 2], [3, 17, 10, 4, 8, 13, 7, 14, 20, 21, 19]], 'first_witness': {'triple': [0, 1, 3], 'x': [2, 1, 4, 2, 2, 0, 0, 4, 1, 3, 0, 0, 0, 0], 'flow': [4, 4, 2, 3, 1, 1, 3, 3, 4, 1, 2, 2, 2, 4, 4, 3, 3, 4, 1, 2, 3, 3, 3, 4, 4, 3, 3, 1, 4, 4, 3, 2, 2], 'nodes': 0}, 'expected_triples': 18, 'common_unsat': False, 'span_unsat': False}, 'CelminsSwart1': {'edges': [[0, 1], [0, 2], [0, 3], [1, 23], [1, 25], [2, 21], [2, 24], [3, 20], [3, 22], [4, 8], [4, 12], [4, 14], [5, 6], [5, 8], [5, 13], [6, 9], [6, 14], [7, 10], [7, 11], [7, 15], [8, 18], [9, 10], [9, 18], [10, 17], [11, 19], [11, 22], [12, 13], [12, 25], [13, 21], [14, 21], [15, 16], [15, 20], [16, 17], [16, 22], [17, 23], [18, 23], [19, 20], [19, 24], [24, 25]], 'matchings': [[0, 5, 7, 11, 12, 19, 20, 21, 24, 26, 33, 34, 38], [0, 6, 8, 11, 13, 15, 18, 23, 27, 28, 30, 35, 36], [1, 3, 8, 10, 14, 15, 17, 20, 24, 29, 31, 32, 38], [1, 4, 7, 9, 12, 17, 22, 25, 26, 29, 30, 34, 37], [2, 4, 6, 10, 13, 16, 19, 21, 25, 28, 32, 35, 36], [2, 3, 5, 9, 14, 16, 18, 22, 23, 27, 31, 33, 37]], 'span_rank': 13, 'cycle_dimension': 14, 'cycles': [[0, 2, 24, 19, 20, 15, 16, 17, 10, 7, 11, 22, 3], [1, 23, 18, 9, 6, 14, 21, 13, 5, 8, 4, 12, 25], [0, 2, 21, 14, 6, 5, 13, 12, 4, 8, 18, 9, 10, 7, 15, 20, 3], [1, 23, 17, 16, 22, 11, 19, 24, 25], [0, 1, 25, 12, 13, 21, 2, 24, 19, 20, 3], [4, 8, 5, 6, 14], [7, 11, 22, 16, 15], [9, 10, 17, 23, 18], [0, 1, 23, 18, 8, 5, 13, 21, 2, 24, 25, 12, 4, 14, 6, 9, 10, 17, 16, 22, 3], [7, 11, 19, 20, 15], [0, 1, 23, 17, 10, 7, 11, 19, 24, 25, 12, 13, 5, 6, 9, 18, 8, 4, 14, 21, 2], [3, 20, 15, 16, 22], [0, 1, 25, 24, 2], [3, 20, 19, 11, 22], [4, 12, 13, 21, 14], [5, 6, 9, 10, 7, 15, 16, 17, 23, 18, 8]], 'first_witness': {'triple': [0, 1, 2], 'x': [3, 2, 1, 2, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 'flow': [3, 4, 3, 4, 4, 3, 1, 1, 2, 2, 1, 2, 2, 4, 4, 3, 4, 1, 3, 1, 1, 1, 2, 2, 2, 1, 2, 4, 1, 1, 3, 3, 1, 2, 3, 3, 1, 1, 2], 'nodes': 7}, 'expected_triples': 16, 'common_unsat': False, 'span_unsat': False}, 'CelminsSwart2': {'edges': [[0, 1], [0, 2], [0, 3], [1, 21], [1, 25], [2, 22], [2, 23], [3, 20], [3, 24], [4, 5], [4, 6], [4, 9], [5, 13], [5, 16], [6, 12], [6, 17], [7, 8], [7, 11], [7, 17], [8, 12], [8, 19], [9, 10], [9, 14], [10, 11], [10, 16], [11, 18], [12, 15], [13, 14], [13, 15], [14, 23], [15, 20], [16, 21], [17, 20], [18, 19], [18, 21], [19, 22], [22, 25], [23, 24], [24, 25]], 'matchings': [[0, 5, 7, 11, 12, 15, 16, 23, 26, 29, 31, 33, 38], [0, 6, 8, 10, 13, 17, 20, 21, 26, 27, 32, 34, 36], [1, 3, 7, 10, 13, 18, 19, 22, 23, 28, 33, 36, 37], [1, 4, 8, 11, 12, 15, 17, 19, 24, 29, 30, 34, 35], [2, 4, 5, 9, 14, 18, 20, 21, 25, 27, 30, 31, 37], [2, 3, 6, 9, 14, 16, 22, 24, 25, 28, 32, 35, 38]], 'span_rank': 12, 'cycle_dimension': 14, 'cycles': [[0, 2, 23, 24, 3], [1, 21, 18, 11, 7, 17, 20, 15, 13, 14, 9, 10, 16, 5, 4, 6, 12, 8, 19, 22, 25], [0, 2, 22, 19, 18, 11, 10, 16, 21, 1, 25, 24, 23, 14, 9, 4, 5, 13, 15, 20, 3], [6, 12, 8, 7, 17], [0, 1, 25, 24, 3], [2, 22, 19, 8, 7, 11, 18, 21, 16, 10, 9, 4, 5, 13, 14, 23], [6, 12, 15, 20, 17], [0, 1, 21, 16, 5, 4, 6, 12, 15, 13, 14, 9, 10, 11, 18, 19, 8, 7, 17, 20, 3], [2, 22, 25, 24, 23], [0, 1, 21, 18, 19, 22, 25, 24, 3, 20, 17, 6, 4, 9, 14, 23, 2], [5, 13, 15, 12, 8, 7, 11, 10, 16], [0, 1, 25, 22, 2], [3, 20, 15, 12, 8, 19, 18, 21, 16, 5, 13, 14, 23, 24], [4, 6, 17, 7, 11, 10, 9]], 'first_witness': {'triple': [0, 1, 2], 'x': [1, 1, 2, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0], 'flow': [1, 3, 1, 4, 2, 2, 1, 3, 3, 1, 1, 3, 2, 4, 4, 2, 4, 4, 2, 3, 1, 1, 2, 3, 3, 2, 2, 1, 1, 3, 3, 2, 4, 3, 4, 4, 1, 4, 2], 'nodes': 5}, 'expected_triples': 4, 'common_unsat': False, 'span_unsat': False}, 'P10dotBlanusa1': {'edges': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 16], [9, 10], [9, 13], [10, 14], [11, 15], [11, 17], [12, 14], [12, 15], [13, 15], [13, 19], [14, 24], [16, 20], [16, 21], [17, 18], [17, 22], [18, 19], [18, 23], [19, 20], [20, 25], [21, 23], [21, 24], [22, 24], [22, 25], [23, 25]], 'matchings': [[0, 5, 9, 11, 14, 17, 18, 19, 26, 29, 30, 35, 38], [0, 5, 9, 11, 14, 16, 20, 23, 25, 26, 30, 34, 37], [1, 4, 6, 7, 15, 16, 19, 21, 24, 29, 31, 33, 35], [1, 3, 7, 12, 13, 15, 17, 22, 25, 28, 32, 34, 37], [2, 4, 6, 8, 10, 18, 20, 22, 24, 27, 31, 33, 36], [2, 3, 8, 10, 12, 13, 21, 23, 27, 28, 32, 36, 38]], 'span_rank': 12, 'cycle_dimension': 14, 'cycles': [[0, 4, 7, 3, 9, 10, 5, 1, 2, 6, 11, 17, 18, 23, 21, 16, 8], [12, 14, 24, 22, 25, 20, 19, 13, 15], [0, 4, 7, 3, 9, 13, 19, 20, 25, 23, 18, 17, 22, 24, 21, 16, 8], [1, 2, 6, 11, 15, 12, 14, 10, 5], [0, 1, 2, 3, 9, 13, 15, 12, 8], [4, 6, 11, 17, 18, 19, 20, 16, 21, 23, 25, 22, 24, 14, 10, 5, 7], [0, 1, 5, 7, 4, 6, 2, 3, 9, 10, 14, 12, 8], [11, 15, 13, 19, 18, 23, 25, 20, 16, 21, 24, 22, 17], [0, 1, 2, 3, 7, 5, 10, 9, 13, 15, 11, 6, 4], [8, 12, 14, 24, 21, 23, 25, 22, 17, 18, 19, 20, 16], [0, 1, 5, 7, 3, 2, 6, 4], [8, 12, 15, 11, 17, 22, 25, 20, 16], [9, 10, 14, 24, 21, 23, 18, 19, 13]], 'first_witness': {'triple': [0, 1, 4], 'x': [3, 2, 0, 4, 0, 0, 0, 0, 1, 1, 0, 0, 0], 'flow': [1, 2, 2, 3, 3, 1, 2, 3, 3, 4, 3, 4, 4, 1, 1, 1, 2, 1, 1, 3, 3, 2, 4, 3, 3, 3, 4, 2, 4, 4, 1, 3, 4, 3, 3, 4, 3, 1, 1], 'nodes': 0}, 'expected_triples': 13, 'common_unsat': False, 'span_unsat': False}, 'P10dotBlanusa2': {'edges': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 16], [9, 10], [9, 13], [10, 14], [11, 15], [11, 17], [12, 14], [12, 15], [13, 15], [13, 18], [14, 19], [16, 20], [16, 21], [17, 18], [17, 22], [18, 23], [19, 20], [19, 24], [20, 25], [21, 23], [21, 24], [22, 24], [22, 25], [23, 25]], 'matchings': [[0, 5, 9, 11, 15, 16, 20, 21, 23, 30, 31, 35, 37], [0, 5, 9, 11, 14, 16, 19, 24, 25, 26, 29, 35, 38], [1, 4, 6, 7, 14, 17, 18, 19, 27, 29, 30, 32, 33], [1, 3, 7, 12, 13, 15, 17, 22, 25, 28, 33, 34, 36], [2, 4, 6, 8, 10, 18, 20, 22, 24, 26, 32, 34, 37], [2, 3, 8, 10, 12, 13, 21, 23, 27, 28, 31, 36, 38]], 'span_rank': 13, 'cycle_dimension': 14, 'cycles': [[0, 4, 7, 3, 9, 13, 18, 17, 22, 24, 19, 14, 10, 5, 1, 2, 6, 11, 15, 12, 8], [16, 20, 25, 23, 21], [0, 4, 7, 3, 9, 13, 15, 12, 14, 10, 5, 1, 2, 6, 11, 17, 18, 23, 21, 16, 8], [19, 20, 25, 22, 24], [0, 1, 2, 3, 9, 10, 5, 7, 4, 6, 11, 17, 18, 13, 15, 12, 14, 19, 20, 16, 8], [21, 23, 25, 22, 24], [0, 1, 5, 7, 4, 6, 2, 3, 9, 10, 14, 12, 8], [11, 15, 13, 18, 23, 25, 22, 17], [16, 20, 19, 24, 21], [0, 1, 2, 3, 7, 5, 10, 9, 13, 15, 11, 6, 4], [8, 12, 14, 19, 20, 25, 23, 18, 17, 22, 24, 21, 16], [0, 1, 5, 7, 3, 2, 6, 4], [8, 12, 15, 11, 17, 22, 25, 20, 16], [9, 10, 14, 19, 24, 21, 23, 18, 13]], 'first_witness': {'triple': [0, 1, 3], 'x': [3, 3, 4, 4, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], 'flow': [1, 2, 2, 2, 4, 1, 1, 3, 3, 1, 1, 1, 3, 2, 1, 1, 1, 2, 4, 3, 4, 3, 3, 4, 3, 2, 4, 2, 1, 3, 4, 3, 4, 2, 3, 4, 2, 1, 2], 'nodes': 0}, 'expected_triples': 14, 'common_unsat': False, 'span_unsat': False}, 'SzekeresInitial': {'edges': [[0, 1], [0, 2], [0, 3], [1, 46], [1, 47], [2, 45], [2, 48], [3, 44], [3, 49], [4, 5], [4, 6], [4, 8], [5, 13], [5, 14], [6, 11], [6, 15], [7, 9], [7, 42], [7, 43], [8, 9], [8, 12], [9, 18], [10, 17], [10, 34], [10, 35], [11, 12], [11, 18], [12, 16], [13, 17], [13, 21], [14, 20], [14, 22], [15, 16], [15, 19], [16, 28], [17, 30], [18, 28], [19, 27], [19, 32], [20, 21], [20, 30], [21, 33], [22, 23], [22, 33], [23, 24], [23, 31], [24, 25], [24, 29], [25, 26], [25, 32], [26, 27], [26, 31], [27, 29], [28, 36], [29, 37], [30, 38], [31, 39], [32, 39], [33, 38], [34, 37], [34, 40], [35, 36], [35, 41], [36, 47], [37, 46], [38, 45], [39, 44], [40, 41], [40, 47], [41, 46], [42, 45], [42, 49], [43, 44], [43, 48], [48, 49]], 'matchings': [[0, 6, 8, 11, 12, 15, 17, 21, 24, 25, 30, 34, 35, 38, 41, 42, 46, 50, 54, 56, 60, 63, 65, 69, 72], [0, 6, 7, 9, 14, 18, 19, 23, 27, 28, 31, 33, 36, 40, 41, 44, 49, 50, 54, 56, 61, 65, 68, 69, 71], [1, 4, 8, 10, 12, 16, 20, 23, 26, 31, 33, 34, 35, 39, 44, 49, 51, 52, 58, 61, 64, 66, 67, 70, 73], [1, 3, 7, 10, 13, 18, 19, 24, 25, 28, 32, 36, 37, 39, 43, 45, 47, 48, 55, 57, 59, 63, 67, 70, 74], [2, 4, 5, 9, 14, 17, 20, 21, 22, 29, 30, 32, 37, 43, 45, 47, 48, 53, 55, 57, 60, 62, 64, 72, 74], [2, 3, 5, 11, 13, 15, 16, 22, 26, 27, 29, 38, 40, 42, 46, 51, 52, 53, 58, 59, 62, 66, 68, 71, 73]], 'span_rank': 12, 'cycle_dimension': 26, 'cycles': [[0, 2, 45, 42, 49, 48, 43, 7, 9, 8, 12, 16, 15, 19, 27, 29, 24, 23, 31, 26, 25, 32, 39, 44, 3], [1, 46, 37, 34, 10, 17, 13, 21, 20, 30, 38, 33, 22, 14, 5, 4, 6, 11, 18, 28, 36, 35, 41, 40, 47], [0, 2, 45, 42, 7, 9, 18, 11, 12, 8, 4, 6, 15, 16, 28, 36, 47, 1, 46, 37, 34, 40, 41, 35, 10, 17, 30, 38, 33, 22, 23, 31, 26, 25, 24, 29, 27, 19, 32, 39, 44, 43, 48, 49, 3], [5, 13, 21, 20, 14], [0, 1, 46, 41, 35, 10, 17, 13, 21, 33, 22, 23, 31, 39, 32, 19, 27, 26, 25, 24, 29, 37, 34, 40, 47, 36, 28, 18, 9, 8, 4, 5, 14, 20, 30, 38, 45, 2, 48, 49, 42, 7, 43, 44, 3], [6, 11, 12, 16, 15], [0, 1, 47, 40, 34, 10, 17, 30, 20, 14, 22, 23, 24, 25, 32, 19, 15, 6, 11, 18, 9, 7, 42, 49, 3], [2, 45, 38, 33, 21, 13, 5, 4, 8, 12, 16, 28, 36, 35, 41, 46, 37, 29, 27, 26, 31, 39, 44, 43, 48], [0, 1, 46, 41, 40, 47, 36, 35, 10, 34, 37, 29, 27, 26, 31, 39, 44, 3, 49, 42, 45, 38, 33, 21, 20, 30, 17, 13, 5, 14, 22, 23, 24, 25, 32, 19, 15, 6, 4, 8, 9, 7, 43, 48, 2], [11, 12, 16, 28, 18], [0, 1, 47, 36, 35, 10, 34, 40, 41, 46, 37, 29, 24, 23, 31, 39, 32, 25, 26, 27, 19, 15, 16, 28, 18, 9, 8, 12, 11, 6, 4, 5, 13, 17, 30, 38, 45, 42, 7, 43, 44, 3, 49, 48, 2], [14, 20, 21, 33, 22]], 'first_witness': None, 'expected_triples': 0, 'common_unsat': True, 'span_unsat': True}, 'SzekeresPositive': {'edges': [[0, 1], [0, 2], [0, 3], [1, 46], [1, 47], [2, 45], [2, 48], [3, 44], [3, 49], [4, 5], [4, 6], [4, 8], [5, 13], [5, 14], [6, 11], [6, 15], [7, 9], [7, 42], [7, 43], [8, 9], [8, 12], [9, 18], [10, 17], [10, 34], [10, 35], [11, 12], [11, 18], [12, 16], [13, 17], [13, 21], [14, 20], [14, 22], [15, 16], [15, 19], [16, 28], [17, 30], [18, 28], [19, 27], [19, 32], [20, 21], [20, 30], [21, 33], [22, 23], [22, 33], [23, 24], [23, 31], [24, 25], [24, 29], [25, 26], [25, 32], [26, 27], [26, 31], [27, 29], [28, 36], [29, 37], [30, 38], [31, 39], [32, 39], [33, 38], [34, 37], [34, 40], [35, 36], [35, 41], [36, 47], [37, 46], [38, 45], [39, 44], [40, 41], [40, 47], [41, 46], [42, 45], [42, 49], [43, 44], [43, 48], [48, 49]], 'matchings': [[0, 6, 8, 9, 15, 16, 20, 22, 26, 29, 31, 34, 37, 40, 45, 47, 48, 57, 58, 59, 61, 68, 69, 70, 72], [0, 5, 7, 11, 12, 14, 16, 24, 27, 31, 33, 35, 36, 39, 45, 46, 50, 54, 57, 58, 60, 63, 69, 71, 73], [1, 3, 7, 10, 13, 18, 19, 23, 26, 27, 28, 33, 39, 43, 44, 49, 50, 53, 54, 55, 56, 62, 68, 70, 74], [1, 4, 8, 10, 12, 17, 19, 23, 25, 30, 32, 35, 36, 38, 41, 42, 46, 51, 52, 61, 64, 65, 66, 67, 73], [2, 3, 6, 11, 13, 15, 18, 21, 24, 25, 28, 34, 37, 40, 41, 42, 47, 49, 51, 59, 63, 65, 66, 67, 71], [2, 4, 5, 9, 14, 17, 20, 21, 22, 29, 30, 32, 38, 43, 44, 48, 52, 53, 55, 56, 60, 62, 64, 72, 74]], 'span_rank': 14, 'cycle_dimension': 26, 'cycles': [[0, 2, 45, 38, 30, 17, 13, 5, 14, 20, 21, 33, 22, 23, 24, 25, 32, 19, 15, 16, 12, 11, 6, 4, 8, 9, 18, 28, 36, 47, 1, 46, 37, 29, 27, 26, 31, 39, 44, 3], [7, 42, 49, 48, 43], [10, 34, 40, 41, 35], [0, 2, 48, 49, 3], [1, 46, 37, 34, 10, 17, 13, 21, 33, 22, 23, 24, 29, 27, 19, 32, 25, 26, 31, 39, 44, 43, 7, 42, 45, 38, 30, 20, 14, 5, 4, 6, 15, 16, 28, 36, 35, 41, 40, 47], [8, 9, 18, 11, 12], [0, 1, 47, 36, 35, 10, 17, 30, 20, 14, 22, 23, 31, 26, 25, 24, 29, 27, 19, 32, 39, 44, 43, 48, 2, 45, 38, 33, 21, 13, 5, 4, 8, 12, 11, 6, 15, 16, 28, 18, 9, 7, 42, 49, 3], [34, 37, 46, 41, 40], [0, 1, 46, 41, 35, 10, 17, 13, 21, 20, 30, 38, 33, 22, 14, 5, 4, 8, 12, 16, 28, 36, 47, 40, 34, 37, 29, 24, 23, 31, 39, 32, 25, 26, 27, 19, 15, 6, 11, 18, 9, 7, 43, 44, 3], [2, 45, 42, 49, 48], [0, 1, 47, 40, 34, 10, 17, 30, 38, 33, 22, 14, 20, 21, 13, 5, 4, 6, 11, 18, 28, 36, 35, 41, 46, 37, 29, 27, 26, 25, 24, 23, 31, 39, 32, 19, 15, 16, 12, 8, 9, 7, 42, 45, 2], [3, 44, 43, 48, 49], [0, 1, 46, 41, 40, 47, 36, 35, 10, 34, 37, 29, 24, 25, 32, 39, 44, 3, 49, 42, 45, 38, 33, 21, 20, 30, 17, 13, 5, 14, 22, 23, 31, 26, 27, 19, 15, 6, 4, 8, 9, 7, 43, 48, 2], [11, 12, 16, 28, 18]], 'first_witness': {'triple': [1, 4, 5], 'x': [0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 1, 4, 2, 2], 'flow': [3, 1, 1, 2, 1, 4, 2, 2, 4, 4, 4, 2, 2, 2, 1, 3, 2, 1, 2, 4, 3, 1, 1, 1, 3, 3, 3, 1, 3, 4, 1, 1, 1, 2, 2, 4, 4, 3, 4, 4, 2, 3, 2, 4, 4, 3, 1, 3, 4, 2, 1, 3, 4, 1, 2, 1, 1, 1, 2, 2, 4, 2, 1, 3, 4, 3, 2, 3, 1, 4, 3, 3, 1, 1, 3], 'cycles': [[0, 2, 45, 38, 30, 17, 13, 5, 14, 20, 21, 33, 22, 23, 24, 25, 32, 19, 15, 16, 12, 11, 6, 4, 8, 9, 18, 28, 36, 47, 1, 46, 37, 29, 27, 26, 31, 39, 44, 3], [7, 42, 49, 48, 43], [10, 34, 40, 41, 35], [0, 2, 48, 49, 3], [1, 46, 37, 34, 10, 17, 13, 21, 33, 22, 23, 24, 29, 27, 19, 32, 25, 26, 31, 39, 44, 43, 7, 42, 45, 38, 30, 20, 14, 5, 4, 6, 15, 16, 28, 36, 35, 41, 40, 47], [8, 9, 18, 11, 12], [0, 1, 47, 36, 35, 10, 17, 30, 20, 14, 22, 23, 31, 26, 25, 24, 29, 27, 19, 32, 39, 44, 43, 48, 2, 45, 38, 33, 21, 13, 5, 4, 8, 12, 11, 6, 15, 16, 28, 18, 9, 7, 42, 49, 3], [34, 37, 46, 41, 40], [0, 1, 46, 41, 35, 10, 17, 13, 21, 20, 30, 38, 33, 22, 14, 5, 4, 8, 12, 16, 28, 36, 47, 40, 34, 37, 29, 24, 23, 31, 39, 32, 25, 26, 27, 19, 15, 6, 11, 18, 9, 7, 43, 44, 3], [2, 45, 42, 49, 48], [0, 1, 47, 40, 34, 10, 17, 30, 38, 33, 22, 14, 20, 21, 13, 5, 4, 6, 11, 18, 28, 36, 35, 41, 46, 37, 29, 27, 26, 25, 24, 23, 31, 39, 32, 19, 15, 16, 12, 8, 9, 7, 42, 45, 2], [3, 44, 43, 48, 49], [0, 1, 46, 41, 40, 47, 36, 35, 10, 34, 37, 29, 24, 25, 32, 39, 44, 3, 49, 42, 45, 38, 33, 21, 20, 30, 17, 13, 5, 14, 22, 23, 31, 26, 27, 19, 15, 6, 4, 8, 9, 7, 43, 48, 2], [11, 12, 16, 28, 18]], 'rank': 14}, 'expected_triples': None, 'common_unsat': False, 'span_unsat': False}}
HOG={1338: [[1, 2, 3], [0, 46, 47], [0, 45, 48], [0, 44, 49], [5, 6, 8], [4, 13, 14], [4, 11, 15], [9, 42, 43], [4, 9, 12], [7, 8, 18], [17, 34, 35], [6, 12, 18], [8, 11, 16], [5, 17, 21], [5, 20, 22], [6, 16, 19], [12, 15, 28], [10, 13, 30], [9, 11, 28], [15, 27, 32], [14, 21, 30], [13, 20, 33], [14, 23, 33], [22, 24, 31], [23, 25, 29], [24, 26, 32], [25, 27, 31], [19, 26, 29], [16, 18, 36], [24, 27, 37], [17, 20, 38], [23, 26, 39], [19, 25, 39], [21, 22, 38], [10, 37, 40], [10, 36, 41], [28, 35, 47], [29, 34, 46], [30, 33, 45], [31, 32, 44], [34, 41, 47], [35, 40, 46], [7, 45, 49], [7, 44, 48], [3, 39, 43], [2, 38, 42], [1, 37, 41], [1, 36, 40], [2, 43, 49], [3, 42, 48]], 1215: [[1, 2, 3], [0, 16, 21], [0, 18, 20], [0, 17, 19], [10, 12, 14], [11, 13, 15], [9, 12, 15], [8, 13, 14], [7, 10, 16], [6, 11, 16], [4, 8, 17], [5, 9, 18], [4, 6, 18], [5, 7, 17], [4, 7, 20], [5, 6, 19], [1, 8, 9], [3, 10, 13], [2, 11, 12], [3, 15, 21], [2, 14, 21], [1, 19, 20]], 1217: [[1, 2, 3], [0, 16, 21], [0, 18, 20], [0, 17, 19], [8, 10, 14], [9, 11, 15], [7, 12, 15], [6, 13, 14], [4, 13, 16], [5, 12, 16], [4, 11, 17], [5, 10, 18], [6, 9, 18], [7, 8, 17], [4, 7, 20], [5, 6, 19], [1, 8, 9], [3, 10, 13], [2, 11, 12], [3, 15, 21], [2, 14, 21], [1, 19, 20]], 968: [[1, 2, 3], [0, 23, 25], [0, 21, 24], [0, 20, 22], [8, 12, 14], [6, 8, 13], [5, 9, 14], [10, 11, 15], [4, 5, 18], [6, 10, 18], [7, 9, 17], [7, 19, 22], [4, 13, 25], [5, 12, 21], [4, 6, 21], [7, 16, 20], [15, 17, 22], [10, 16, 23], [8, 9, 23], [11, 20, 24], [3, 15, 19], [2, 13, 14], [3, 11, 16], [1, 17, 18], [2, 19, 25], [1, 12, 24]], 970: [[1, 2, 3], [0, 21, 25], [0, 22, 23], [0, 20, 24], [5, 6, 9], [4, 13, 16], [4, 12, 17], [8, 11, 17], [7, 12, 19], [4, 10, 14], [9, 11, 16], [7, 10, 18], [6, 8, 15], [5, 14, 15], [9, 13, 23], [12, 13, 20], [5, 10, 21], [6, 7, 20], [11, 19, 21], [8, 18, 22], [3, 15, 17], [1, 16, 18], [2, 19, 25], [2, 14, 24], [3, 23, 25], [1, 22, 24]], 57244: [[1, 2, 3], [0, 48, 49], [0, 47, 51], [0, 46, 50], [5, 6, 39], [4, 28, 38], [4, 27, 37], [9, 12, 30], [9, 10, 29], [7, 8, 13], [8, 30, 35], [31, 32, 33], [7, 15, 29], [9, 20, 22], [16, 17, 31], [12, 16, 23], [14, 15, 26], [14, 18, 23], [17, 26, 34], [20, 24, 36], [13, 19, 25], [22, 25, 35], [13, 21, 24], [15, 17, 27], [19, 22, 28], [20, 21, 28], [16, 18, 27], [6, 23, 26], [5, 24, 25], [8, 12, 42], [7, 10, 42], [11, 14, 45], [11, 36, 44], [11, 34, 43], [18, 33, 44], [10, 21, 45], [19, 32, 43], [6, 38, 41], [5, 37, 40], [4, 40, 41], [38, 39, 49], [37, 39, 46], [29, 30, 48], [33, 36, 47], [32, 34, 47], [31, 35, 46], [3, 41, 45], [2, 43, 44], [1, 42, 51], [1, 40, 50], [3, 49, 51], [2, 48, 50]], 57278: [[1, 2, 3], [0, 46, 47], [0, 49, 51], [0, 48, 50], [5, 6, 45], [4, 36, 38], [4, 35, 37], [8, 9, 44], [7, 30, 32], [7, 29, 31], [11, 12, 28], [10, 23, 26], [10, 24, 25], [17, 20, 43], [27, 40, 42], [21, 27, 39], [20, 33, 41], [13, 18, 33], [17, 19, 41], [18, 20, 22], [13, 16, 19], [15, 25, 40], [19, 24, 26], [11, 24, 43], [12, 22, 23], [12, 21, 26], [11, 22, 25], [14, 15, 31], [10, 29, 30], [9, 28, 32], [8, 28, 31], [9, 27, 30], [8, 29, 34], [16, 17, 36], [32, 37, 38], [6, 38, 44], [5, 33, 37], [6, 34, 36], [5, 34, 35], [15, 42, 47], [14, 21, 47], [16, 18, 51], [14, 39, 50], [13, 23, 46], [7, 35, 46], [4, 48, 49], [1, 43, 44], [1, 39, 40], [3, 45, 51], [2, 45, 50], [3, 42, 49], [2, 41, 48]], 19669: [[1, 2, 3], [0, 12, 14], [0, 13, 15], [0, 16, 17], [7, 9, 11], [6, 8, 9], [5, 10, 11], [4, 8, 10], [5, 7, 12], [4, 5, 15], [6, 7, 14], [4, 6, 13], [1, 8, 16], [2, 11, 17], [1, 10, 17], [2, 9, 16], [3, 12, 15], [3, 13, 14]], 2760: [[1, 2, 3], [0, 15, 17], [0, 14, 16], [0, 12, 13], [5, 9, 11], [4, 7, 8], [7, 9, 12], [5, 6, 13], [5, 10, 12], [4, 6, 16], [8, 13, 17], [4, 14, 15], [3, 6, 8], [3, 7, 10], [2, 11, 17], [1, 11, 16], [2, 9, 15], [1, 10, 14]]}
ISOMORPHISMS=[(False, 57278, [45, 48, 3, 0, 49, 51, 50, 2, 42, 39, 15, 21, 14, 47, 27, 40, 1, 41, 16, 20, 13, 18, 33, 19, 17, 22, 24, 12, 10, 26, 23, 25, 11, 43, 36, 5, 38, 35, 37, 4, 34, 6, 32, 8, 30, 31, 29, 7, 28, 9, 44, 46]), (True, 57244, [12, 29, 8, 10, 7, 42, 9, 30, 13, 22, 24, 28, 20, 21, 19, 25, 35, 48, 51, 50, 3, 1, 2, 49, 0, 40, 39, 4, 6, 38, 41, 5, 37, 46, 27, 23, 17, 14, 26, 15, 18, 16, 34, 33, 43, 36, 44, 11, 47, 32, 31, 45])]
BLANUSA_ISOMORPHISMS=[['dot2', 2760, [3, 12, 8, 5, 13, 6, 10, 7, 0, 4, 9, 17, 1, 2, 11, 16, 14, 15]], ['dot3', 19669, [11, 6, 5, 8, 4, 10, 9, 7, 13, 12, 1, 14, 17, 2, 16, 0, 15, 3]]]
def hogedges(i):return norm((v,w) for v,row in enumerate(HOG[i]) for w in row if v<w)

def verify_matching_cover(E,C):
    n,_=graphcheck(E);m=len(E)
    assert len(C)==6 and all(len(c)==n//2 for c in C)
    assert all(sorted(v for e in c for v in E[e])==list(range(n)) for c in C)
    assert Counter(e for c in C for e in c)==Counter({e:2 for e in range(m)})

def perfect_matchings(E):
    n=max(max(e) for e in E)+1;A=[[] for _ in range(n)]
    for i,(u,v) in enumerate(E):A[u].append((v,i));A[v].append((u,i))
    count=0
    def rec(U):
        nonlocal count
        if not U:count+=1;return
        js=[i for i in range(n) if U>>i&1]
        u=min(js,key=lambda u:sum(bool(U>>v&1) for v,e in A[u]))
        for v,e in A[u]:
            if U>>v&1:rec(U^(1<<u)^(1<<v))
    rec((1<<n)-1);return count

def replay():
    W,n,s=multipole(WE,WP);assert (len(W),n,s)==(315,1036,540)
    F=F_relation(W);assert len(F)==1380
    direct,n,s=multipole(FE,FP);assert direct==F and (n,s)==(12916,4800)
    print('W/F exact boundaries',len(W),len(F),'direct F nodes',n,'solutions',s)
    for sw,id,m in ISOMORPHISMS:
        assert sorted(m)==list(range(52))
        E=G52(sw);assert norm((m[a],m[b]) for a,b in E)==hogedges(id)
        assert test_G52_pcolor(F,sw)==(0,0)
        print('primary source 52 isomorphism',sw,id,'P-color impossible')
    for name,id,m in BLANUSA_ISOMORPHISMS:
        assert sorted(m)==list(range(18))
        E=norm(DATA[name]['edges']);assert norm((m[a],m[b]) for a,b in E)==hogedges(id)
        print('Blanusa source isomorphism',name,id)
    for name,base in [('P10dotBlanusa1','dot3'),('P10dotBlanusa2','dot2')]:
        Q=norm(DATA[base]['edges']);e,f=(0,1),(2,3)
        assert e in Q and f in Q
        E=list(WE)+[(a+8,b+8) for a,b in Q if (a,b) not in (e,f)]
        E += [(WP[0],e[0]+8),(WP[2],e[1]+8),(WP[1],f[0]+8),(WP[3],f[1]+8)]
        assert norm(E)==norm(DATA[name]['edges'])
    assert perfect_matchings(hogedges(1338))==1216
    full_expected={"K4":12,"Petersen":20,"flower5":4,"flower7":1,"dot2":8,"dot3":4,"G52a":1,"G52b":0,"Loupekine1":4,"Loupekine2":6,"CelminsSwart1":6,"CelminsSwart2":0,"SzekeresInitial":0,"SzekeresPositive":0,"P10dotBlanusa1":1,"P10dotBlanusa2":1}
    for name,r in DATA.items():
        E=norm(r['edges']);C=r['matchings'];n,g=graphcheck(E)
        verify_matching_cover(E,C)
        cycles,groups,cv=cycle_vectors(E,C)
        assert cv==r['cycles'] and rank5(cycles)==r['span_rank'] and len(E)-n+1==r['cycle_dimension']
        if r['first_witness'] is not None:
            x=r['first_witness']['x'];f=verify_flow(E,cycles,groups,x,False)
            assert f==r['first_witness']['flow']
            assert len({groups[i] for i,v in enumerate(x) if v})<=3
        if r['span_unsat']:
            x,nodes,status=solve_flow(E,cycles,groups)
            assert x is None and status=='exhaustive UNSAT'
        if r['common_unsat']:
            x,nodes,status=solve_flow(E,cycles,groups,True)
            assert x is None and status=='exhaustive UNSAT'
        good=0;bad=0
        for t in combinations(range(6),3):
            x,nodes,status=solve_flow(E,cycles,groups,active=t)
            assert status!='capped'
            if x is None:bad+=1
            else:verify_flow(E,cycles,groups,x,False);good+=1
        if r['expected_triples'] is not None:assert good==r['expected_triples']
        else:assert name=="SzekeresPositive" and good==1
        fullgood=0
        for t in combinations(range(6),3):
            x,nodes,status=solve_flow(E,cycles,groups,active=t,full=True)
            assert status!='capped'
            if x is not None:
                verify_flow(E,cycles,groups,x,False)
                assert all(x[i]!=0 for i,j in enumerate(groups) if j in t)
                fullgood+=1
        assert fullgood==full_expected[name]
        print(name,n,len(E),g,'span',r['span_rank'],'/',r['cycle_dimension'],'triple SAT',good,'UNSAT',bad,'full-support SAT',fullgood)
if __name__=='__main__':replay()

```

## Observed output

```text
W/F exact boundaries 315 1380 direct F nodes 12916 solutions 4800
primary source 52 isomorphism False 57278 P-color impossible
primary source 52 isomorphism True 57244 P-color impossible
Blanusa source isomorphism dot2 2760
Blanusa source isomorphism dot3 19669
K4 4 6 3 span 3 / 3 triple SAT 20 UNSAT 0 full-support SAT 12
Petersen 10 15 5 span 6 / 6 triple SAT 20 UNSAT 0 full-support SAT 20
flower5 20 30 5 span 11 / 11 triple SAT 14 UNSAT 6 full-support SAT 4
flower7 28 42 6 span 11 / 15 triple SAT 8 UNSAT 12 full-support SAT 1
dot2 18 27 5 span 9 / 10 triple SAT 20 UNSAT 0 full-support SAT 8
dot3 18 27 5 span 9 / 10 triple SAT 20 UNSAT 0 full-support SAT 4
G52a 52 78 5 span 18 / 27 triple SAT 2 UNSAT 18 full-support SAT 1
G52b 52 78 5 span 20 / 27 triple SAT 3 UNSAT 17 full-support SAT 0
Loupekine1 22 33 5 span 11 / 12 triple SAT 17 UNSAT 3 full-support SAT 4
Loupekine2 22 33 5 span 11 / 12 triple SAT 18 UNSAT 2 full-support SAT 6
CelminsSwart1 26 39 5 span 13 / 14 triple SAT 16 UNSAT 4 full-support SAT 6
CelminsSwart2 26 39 5 span 12 / 14 triple SAT 4 UNSAT 16 full-support SAT 0
P10dotBlanusa1 26 39 5 span 12 / 14 triple SAT 13 UNSAT 7 full-support SAT 1
P10dotBlanusa2 26 39 5 span 13 / 14 triple SAT 14 UNSAT 6 full-support SAT 1
SzekeresInitial 50 75 5 span 12 / 26 triple SAT 0 UNSAT 20 full-support SAT 0
SzekeresPositive 50 75 5 span 14 / 26 triple SAT 1 UNSAT 19 full-support SAT 0

```
