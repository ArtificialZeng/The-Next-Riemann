Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Campaign XXXI · final six-gate audit and replay

**Outcome B: eligible for independent promotion review, not an admission or proof.**

1. **Counterexamples first.** Solve the assembled instance, not a pinned fragment. All tested cyclic joins, branched skeletons, eligible perturbations, census fixtures and planar tensions succeeded. No timeout is a negative certificate. All counts refer to labeled tests unless otherwise stated.
2. **Native semantics.** The [module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseThree.lean) imports both frozen phases. Vertices and edges are independent types. Loops cancel in divergence and contribute no cut edge. Parallel occurrences are never merged for flow assignment. The gauge proof flips each selected current, including a loop if selected.
3. **Calibration.** Phase 2 refuted every strict coordinatewise tightening. Here two explicit unbounded families have nonempty cuts of size at least three, degree-three vertices and a protected chord outside every 4-edge-connected subgraph. One family separates particular NZ5 assignments; the other forces large magnitudes in arbitrarily many distinct cells.
4. **Two projections.** The Phase 1 conditional 5-flow and 3-flow implications are unchanged. Even perfect survival does not make their hypotheses available. Nothing here proves the universal conjecture.
5. **Anti-collapse.** Exact local-to-global gluing needs the same signed currents on all common indices. Independent projections, even with a common net flux, overcount. Conversely some tested blocks project onto the entire three-port alphabet and impose no additional skeleton-level existence obstruction at those caps. Neither observation proves independence from the conjunction.
6. **Audit and sources.** See [priority record](firewall.md) and [verification](verification.txt). Only the stated Lean results are formal theorems. All solver counts and fixture identifications below are separate finite evidence.

## Exact networks

The Phase 2 control has 1,296 core vectors and 9,090 outside vectors; 782 coincide. Every new host is assembled before classification. Check connectivity and run unit-capacity undirected augmentations up to four between adjacent endpoints. A nonempty cut crosses an edge, so these tests detect every cut smaller than four. Equal endpoint pairs share a cut class but carry separate signed variables.

For each block use one finite relation per vertex enforcing Kirchhoff, with the recomputed domain of every edge and dangling port. Join on common edge variables and project out internal variables only once all factors containing them are included. For internally protected rings use the equivalent cyclic K4 transfer (4⁶ internal sign/magnitude assignments and 16 possible pairs at a seam). The result is the set of extendible port tuples, not a count of internal flows.

A cyclic seam is a triple of links, **not necessarily a cut**. For a block with input x and output y record the Boolean relation R(x,y), undoing local sign and permutation conventions. Flux is conserved, but one must still enforce every R. The trace of the ordered product of these 0/1 matrices counts precisely the global seam assignments. The replay uses integer path counts with return to the initial triple, and reconstructs a closed witness. The relaxation intersects only adjacent marginal sets and insists on one flux across the cycle. The reported difference counts spurious tuples.

The initial 14 cycles include 3, 4, 5, 6 and 8 blocks, K4 and odd-clique controls, JLPT rings, punctured Petersen, both Blanuša, Flower J5, both Loupekine and both Celmins–Swart inputs. An additional six cycles remove the named ring cores, including a 12-block repeat. Then exhaust all 6³ port permutations on a Petersen puncture and two punctured K5s. For this sweep also inspect the six balanced states with magnitudes at most two. No one block permits all 36 transitions on these states in those trials. The composed relation has a full diagonal. The semigroup check concerns the measured transfer relations, **not** arbitrary reassembly with changed cut classes.

Three further networks use cubic K4, triangular-prism and K3,3 skeletons. Each skeleton vertex has a punctured Petersen cell with three internal skeleton incidences and an actual three-cut to a private ring. A cell contributes the number of terminal triples compatible with each signed skeleton triple. Multiply these weights and sum over shared skeleton variables exactly once. A second unweighted computation counts skeleton assignments; K4 is independently checked over 8⁶ tuples. Terminal cuts are disjoint. It is the constraints, not crossing minimum-cut shores, that overlap around the cycles.

## Perturbations and census

The fixture arrays derive from [Phase 2](../round-xc/six-gate-audit.md) and the earlier snark screens. Seeds 910073 and 910131 separate graph generation from the search. The 12 base records include two Petersen/Blanuša dot products and both 52-vertex examples. Use all eligible cubic vertices through order 26 and a stride of four on the larger inputs. Triangle insertions use a host with an added chord. The 3-sums delete the chosen snark vertex and the temporary three-port vertex on the other side. K5,5 is directly verified 5-regular and 5-edge-connected; it is a test core, not a published catalogue identification.

For each of K3,3, prism, six-rim wheel and K3,4 vary four marked multiplicities independently through 1..5. This is a complete 4 × 5⁴ **restricted labeled sweep**, not all six- and seven-vertex graphs. Check min-cuts independently by enumerating shores; retain mixed instances with at least four odd vertices. The 868 filtered configurations are not counted as successes. For eligible inputs an orientation gives integral interval transshipment, with exact signed-domain backtracking as fallback. Verify conservation and bounds before counting a witness. Iteratively peel protected edges across cuts below four in the remaining protected subgraph: each removal is forced by restriction of cuts, and the final components satisfy the four-cut test.

## Planar tests

Seed 91091. Construct 16 Steinberg edge-amalgam trees, 12 one- or two-lane annuli, 96 odd-wheel cluster grids with subdivided corridors and 120 interlocking wheel/K4 grids. In the high-girth construction each corridor has length at least three, so grid cycles after contracting clusters have length at least 12; no large-girth claim is made for the whole graph. Planarity is by the disk, edge-amalgam and corridor constructions, not an embedding theorem in Lean.

Recompute triangle membership. Validate every integer difference directly. A bounded-span witness settles unrestricted feasibility; failure in that window would not settle infeasibility. The unrestricted search fixes one root per component, bounds remaining labels by weighted shortest-path distances and uses reflection. Ten instances exercise that search directly. The observed maximum span is not a minimality result. The single-edge Steinberg tests pin the absolute jump in each permitted way and verify it again on the resulting labels. They do not grant independent control of two pins in the same graph.

## Deterministic reproduction

Run with CPython 3 and assertions enabled, from this directory:

    sed -n '/^```python$/,/^```$/{/^```/!p;}' six-gate-audit.md > /tmp/replay.py
    python3 /tmp/replay.py

The single file uses only the standard library. Independent blocks run in order before later blocks redefine local solver names. No downloaded data, no external solver. The exact joins can use substantial memory.

```python
# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Round XCI: exact signed multi-interface closure without pairwise relaxation."""
from itertools import product,combinations
from collections import defaultdict,Counter,deque
from functools import lru_cache
import hashlib
def norm(E):return tuple(sorted(tuple(sorted(e)) for e in E))
def V(E):return 1+max((max(e) for e in E),default=-1)
def vals(c):return tuple(range(-c,0))+tuple(range(1,c+1))
def flowcap(n,E,s,t,limit=4):
    A=[defaultdict(int) for _ in range(n)]
    for u,v in E:
        if u!=v:A[u][v]+=1;A[v][u]+=1
    count=0
    while count<limit:
        pre={s:None};Q=deque([s])
        while Q and t not in pre:
            u=Q.popleft()
            for v,c in A[u].items():
                if c and v not in pre:pre[v]=u;Q.append(v)
        if t not in pre:break
        d=limit-count;u=t
        while u!=s:v=pre[u];d=min(d,A[v][u]);u=v
        u=t
        while u!=s:v=pre[u];A[v][u]-=d;A[u][v]+=d;u=v
        count+=d
    return count
def caps(E):
    n=V(E);reach={0}
    for _ in range(n):
        nex=reach|{v for u,w in E for v in ((w,) if u in reach else (u,) if w in reach else ())}
        if nex==reach:break
        reach=nex
    assert len(reach)==n
    d={e:flowcap(n,E,*e) for e in sorted(set(E)) if e[0]!=e[1]}
    assert min(d.values(),default=4)>=3,('under-three-cut',[(e,c) for e,c in d.items() if c<3])
    return tuple(2 if u==v or d[u,v]>=4 else 4 for u,v in E)
@lru_cache(None)
def allowed(ds):
    if not ds:return ((),)
    return tuple(z for z in product(*ds) if sum(z)==0)
def factor(varsign,c):
    varsign=sorted(varsign);z=allowed(tuple(vals(c[i]) for i,s in varsign))
    return tuple(i for i,s in varsign),set(tuple(x*s for x,(i,s) in zip(row,varsign)) for row in z)
def join_project(f,g,elim=()):
    va,A=f;vb,B=g
    shared=sorted(set(va)&set(vb));keyA=[va.index(i) for i in shared];keyB=[vb.index(i) for i in shared]
    out=tuple(i for i in sorted(set(va)|set(vb)) if i not in elim)
    loc=[(0,va.index(i)) if i in va else (1,vb.index(i)) for i in out]
    tuple_expr=lambda w:'('+''.join(x+',' for x in w)+')'
    getA=eval('lambda a:'+tuple_expr(['a[%d]'%i for i in keyA]),{'__builtins__':{}})
    getB=eval('lambda b:'+tuple_expr(['b[%d]'%i for i in keyB]),{'__builtins__':{}})
    merge=eval('lambda a,b:'+tuple_expr([('a' if k==0 else 'b')+'[%d]'%j for k,j in loc]),{'__builtins__':{}})
    ix=defaultdict(list)
    for b in B:ix[getB(b)].append(b)
    Z=set()
    for a in A:
        for b in ix.get(getA(a),()):Z.add(merge(a,b))
    return out,Z
def project(f,elim):
    v,A=f;ix=[j for j,i in enumerate(v) if i not in elim]
    return tuple(v[j] for j in ix),{tuple(a[j] for j in ix) for a in A}
@lru_cache(None)
def local_divergences():
    X=set();EE=tuple(combinations(range(4),2))
    for fs in product(vals(2),repeat=6):
        d=[0]*4
        for (a,b),f in zip(EE,fs):d[a]+=f;d[b]-=f
        X.add(tuple(d))
    return X
STATES=tuple(product(vals(2),repeat=2))
@lru_cache(None)
def transfer(local):
    X=local_divergences()
    return tuple(sum(1<<j for j,(c,d) in enumerate(STATES)
                     if (a-local[0],b-local[1],-c-local[2],-d-local[3]) in X)
                 for a,b in STATES)
@lru_cache(None)
def compose(A,B):
    Z=[]
    for s in A:
        r=0
        while s:
            bit=s&-s;s-=bit;r|=B[bit.bit_length()-1]
        Z.append(r)
    return tuple(Z)
def balanced_vectors(domains):
    if not domains:yield ();return
    for p in product(*domains[:-1]):
        x=-sum(p)
        if x in domains[-1]:yield p+(x,)
def ring(m):
    E=[(4*i+a,4*i+b) for i in range(m) for a,b in combinations(range(4),2)]
    E += [(4*i+2+j,4*((i+1)%m)+j) for i in range(m) for j in range(2)]
    return norm(E)
@lru_cache(None)
def ring_relation(m,ports,pcaps):
    loc=[[(j,v%4) for j,v in enumerate(ports) if v//4==i] for i in range(m)]
    R=set();Id=tuple(1<<i for i in range(16));Z=transfer((0,0,0,0))
    for fs in balanced_vectors(tuple(vals(c) for c in pcaps)):
        A=Id
        for L in loc:
            if L:
                q=[0]*4
                for j,k in L:q[k]+=fs[j]
                B=transfer(tuple(q))
            else:B=Z
            A=compose(A,B)
            if not any(A):break
        if any(x>>i&1 for i,x in enumerate(A)):R.add(fs)
    return frozenset(R)
@lru_cache(None)
def relation(E,cc,ports,pcaps):
    # Canonical local orientation: all retained ports point out of this block.
    # Consequence: sum of retained port values is zero. Internal graph is arbitrary.
    n=V(E);m=len(E);C=cc+pcaps;I=[[] for _ in range(n)]
    for j,(a,b) in enumerate(E):
        if a!=b:I[a].append((j,1));I[b].append((j,-1))
    for j,a in enumerate(ports):I[a].append((m+j,1))
    if n%4==0 and n>=12 and E==ring(n//4) and all(c==2 for c in cc):
        return ring_relation(n//4,ports,pcaps),0
    FF=[factor(L,C) for L in I];pending=set(range(m));peak=max(map(lambda f:len(f[1]),FF),default=0)
    while pending:
        incs={x:[i for i,f in enumerate(FF) if x in f[0]] for x in pending}
        def cost(x):
            fs=[FF[i] for i in incs[x]];U=set().union(*(set(f[0]) for f in fs))-{x}
            return sum(3 if C[i]==4 else 2 for i in U),sum(len(f[1]) for f in fs),x
        x=min(pending,key=cost);ii=incs[x];L=[FF[i] for i in ii]
        if not L:pending.remove(x);continue
        FF=[f for i,f in enumerate(FF) if i not in ii];L.sort(key=lambda f:len(f[1]))
        f=L[0]
        for g in L[1:-1]:f=join_project(f,g)
        if len(L)>1:f=join_project(f,L[-1],(x,))
        else:f=project(f,(x,))
        peak=max(peak,len(f[1]));FF.append(f);pending.remove(x)
    FF.sort(key=lambda f:len(f[1]));f=((),{()})
    for g in FF:f=join_project(f,g)
    assert f[0]==tuple(range(m,m+len(ports)))
    return frozenset(f[1]),peak
def petersen():
    return norm([(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])
def flower(n):
    E=[]
    for i in range(n):
        E += [(4*i,4*i+j) for j in (1,2,3)]
        E += [(4*i+1,4*((i+1)%n)+1)]
        if i<n-1:E += [(4*i+2,4*(i+1)+2),(4*i+3,4*(i+1)+3)]
        else:E += [(4*i+2,3),(4*i+3,2)]
    return norm(E)
def K(n):return norm(combinations(range(n),2))
def removed_edges(E,ids):
    return tuple(e for j,e in enumerate(E) if j not in ids),sum((E[i] for i in ids),())
def removed_vertices(E,vs):
    vs=set(vs);R={v:i for i,v in enumerate(x for x in range(V(E)) if x not in vs)}
    out=tuple(R[b if a in vs else a] for a,b in E if (a in vs)!=(b in vs))
    return norm((R[a],R[b]) for a,b in E if a in R and b in R),out
def choose_three(E):
    # near one region so induced-width elimination is cheap; independent endpoints.
    return next(S for S in combinations(range(len(E)),3) if len(set(sum((E[i] for i in S),())))==6)
def block(name,E,ports):assert len(ports)==6;return name,E,tuple(ports)
def assemble(blocks,perms=None):
    # cyclic links, outgoing port indices3,4,5 to next incoming0,1,2.
    l=len(blocks);off=[];n=0;E=[];local=[];links=[]
    for name,ee,p in blocks:
        off.append(n);local.append([(a+n,b+n) for a,b in ee]);E+=local[-1];n+=V(ee)
    for i in range(l):
        j=(i+1)%l;pp=blocks[i][2];qq=blocks[j][2];sigma=perms[i] if perms else (0,1,2)
        links.append([(pp[3+k]+off[i],qq[sigma[k]]+off[j]) for k in range(3)])
        E += links[-1]
    E=norm(E);C=caps(E)
    # For duplicate edges use multiplicity invariant (cut type endpoint dependent), so cap dict safe.
    CD=dict(zip(E,C));T=[]
    for i,(name,ee,p) in enumerate(blocks):
        left=links[(i-1)%l];right=links[i]
        # sort incoming link by *local incoming port index*, invert permutation.
        pi=(perms[(i-1)%l] if perms else (0,1,2))
        icaps=tuple(CD[tuple(sorted(left[pi.index(k)]))] for k in range(3))
        ocaps=tuple(CD[tuple(sorted(e))] for e in right)
        f,peak=relation(ee,tuple(CD[e] for e in local[i]),p,icaps+ocaps)
        # common ring link ordering: incoming variables signs reversed; reorder to previous outgoing order.
        A={(tuple(-z[pi[k]] for k in range(3)),z[3:]) for z in f}
        assert all(sum(x)==sum(y) for x,y in A)
        assert A
        T.append((A,peak,icaps,ocaps))
    return E,C,T
def full_cycle(T):
    # Each edge of the block cycle carries a triple of signed integer currents.
    # Enumerate every possible starting triple. Dynamic path counts, requiring
    # exact closure after traversal, count each globally compatible assignment once.
    A=[defaultdict(list) for t in T]
    for i,(R,*_) in enumerate(T):
        for x,y in sorted(R):A[i][x].append(y)
    # Count all closed walks, using sum preservation to partition state sizes <= 48.
    starts=set(A[0]);count=0;by_sum=Counter();witness=None
    for s in sorted(starts):
        D={s:1}
        for a in A:
            F=defaultdict(int)
            for u,c in D.items():
                for v in a.get(u,()):F[v]+=c
            D=F
            if not D:break
        got=D.get(s,0)
        count+=got;by_sum[sum(s)]+=got
        if got and witness is None:
            # Trace one exact compatible state assignment, using backward reachable sets.
            Q=[{s}]
            for a in reversed(A):
                Q.append({u for u,vs in a.items() if any(v in Q[-1] for v in vs)})
            u=s;path=[u]
            for i,a in enumerate(A):
                u=next(v for v in a[u] if v in Q[len(A)-i-1]);path.append(u)
            assert path[-1]==s and all((path[i],path[i+1]) in T[i][0] for i in range(len(T)))
            witness=path
    assert count==sum(by_sum.values())
    # Pairwise projection criterion is weaker: adjacent nonempty common states.
    common=[{y for x,y in T[i][0]}&{x for x,y in T[(i+1)%len(T)][0]} for i in range(len(T))]
    pair=[len(x) for x in common]
    h=[Counter(map(sum,x)) for x in common]
    import math
    relax=sum(math.prod(q[k] for q in h) for k in h[0])
    assert relax>count
    return count,dict(sorted(by_sum.items())),pair,witness,relax

def test_cycle(name,blocks,perms=None):
    E,C,T=assemble(blocks,perms)
    count,by_sum,pair,wit,relax=full_cycle(T)
    print(name,'blocks',[b[0] for b in blocks],'V,E',V(E),len(E),'safe,danger',C.count(2),C.count(4),
          'relations',[len(t[0]) for t in T],'peaks',[t[1] for t in T],'pair overlaps',pair,
          'closed',count,'marginal-compatible common flux',relax,'false positives',relax-count,'byflux',by_sum,'witness',wit,flush=True)
    if not count:
        print('COUNTEREXAMPLE',E,C,flush=True);raise AssertionError(name)
    return E,C,T

def prior782():
    # Previous Phase2: two K4 rings, three ports on each, shared P10-vw outside.
    c=ring(3);o,po=removed_vertices(petersen(),(0,2))
    E=norm(list(c)+[(a+12,b+12) for a,b in c]+[(a+24,b+24) for a,b in o]+[(a,b+24) for a,b in zip((0,1,2,12,13,14),po)])
    C=caps(E);A,_=relation(c,(2,)*24,(0,1,2),(4,)*3)
    B,_=relation(o,(4,)*len(o),po,(4,)*6)
    assert len(A)==36 and len(B)==9090
    I={x+y for x in A for y in A if tuple(-z for z in x+y) in B}
    assert len(I)==782
    print('Phase2 exact 782',V(E),len(E),C.count(2),C.count(4),len(A)**2,len(B),len(I),flush=True)

NAMED={'dot2': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 13], [9, 10], [9, 14], [10, 15], [11, 12], [11, 16], [12, 17], [13, 15], [13, 16], [14, 16], [14, 17], [15, 17]], 'dot3': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 11], [6, 16], [8, 12], [8, 13], [9, 10], [9, 14], [10, 11], [10, 15], [11, 12], [12, 17], [13, 15], [13, 16], [14, 16], [14, 17], [15, 17]], 'Loupekine1': [[0, 1], [0, 2], [0, 3], [1, 16], [1, 21], [2, 18], [2, 20], [3, 17], [3, 19], [4, 10], [4, 12], [4, 14], [5, 11], [5, 13], [5, 15], [6, 9], [6, 12], [6, 15], [7, 8], [7, 13], [7, 14], [8, 10], [8, 16], [9, 11], [9, 16], [10, 17], [11, 18], [12, 18], [13, 17], [14, 20], [15, 19], [19, 21], [20, 21]], 'Loupekine2': [[0, 1], [0, 2], [0, 3], [1, 16], [1, 21], [2, 18], [2, 20], [3, 17], [3, 19], [4, 8], [4, 10], [4, 14], [5, 9], [5, 11], [5, 15], [6, 7], [6, 12], [6, 15], [7, 13], [7, 14], [8, 13], [8, 16], [9, 12], [9, 16], [10, 11], [10, 17], [11, 18], [12, 18], [13, 17], [14, 20], [15, 19], [19, 21], [20, 21]], 'CelminsSwart1': [[0, 1], [0, 2], [0, 3], [1, 23], [1, 25], [2, 21], [2, 24], [3, 20], [3, 22], [4, 8], [4, 12], [4, 14], [5, 6], [5, 8], [5, 13], [6, 9], [6, 14], [7, 10], [7, 11], [7, 15], [8, 18], [9, 10], [9, 18], [10, 17], [11, 19], [11, 22], [12, 13], [12, 25], [13, 21], [14, 21], [15, 16], [15, 20], [16, 17], [16, 22], [17, 23], [18, 23], [19, 20], [19, 24], [24, 25]], 'CelminsSwart2': [[0, 1], [0, 2], [0, 3], [1, 21], [1, 25], [2, 22], [2, 23], [3, 20], [3, 24], [4, 5], [4, 6], [4, 9], [5, 13], [5, 16], [6, 12], [6, 17], [7, 8], [7, 11], [7, 17], [8, 12], [8, 19], [9, 10], [9, 14], [10, 11], [10, 16], [11, 18], [12, 15], [13, 14], [13, 15], [14, 23], [15, 20], [16, 21], [17, 20], [18, 19], [18, 21], [19, 22], [22, 25], [23, 24], [24, 25]]}


def weighted_join_sum(f,g,elim=()):
    va,A=f;vb,B=g
    shared=sorted(set(va)&set(vb));ka=[va.index(i) for i in shared];kb=[vb.index(i) for i in shared]
    out=tuple(i for i in sorted(set(va)|set(vb)) if i not in elim)
    loc=[(0,va.index(i)) if i in va else (1,vb.index(i)) for i in out]
    ix=defaultdict(list)
    for b,w in B.items():ix[tuple(b[i] for i in kb)].append((b,w))
    Z=defaultdict(int)
    for a,w in A.items():
        for b,z in ix.get(tuple(a[i] for i in ka),()):
            ab=(a,b);Z[tuple(ab[k][j] for k,j in loc)]+=w*z
    return out,dict(Z)
def weighted_project(f,elim):
    v,A=f;ii=[j for j,i in enumerate(v) if i not in elim];Z=defaultdict(int)
    for x,w in A.items():Z[tuple(x[j] for j in ii)]+=w
    return tuple(v[i] for i in ii),dict(Z)
def exact_network_count(F):
    pending=set().union(*(set(v) for v,A in F));peak=0
    while pending:
        x=min(pending,key=lambda x:(len(set().union(*(set(v) for v,A in F if x in v))),x))
        L=[f for f in F if x in f[0]];F=[f for f in F if x not in f[0]]
        L.sort(key=lambda f:len(f[1]));f=L[0]
        for g in L[1:-1]:f=weighted_join_sum(f,g)
        if len(L)>1:f=weighted_join_sum(f,L[-1],(x,))
        else:f=weighted_project(f,(x,))
        F.append(f);pending.remove(x);peak=max(peak,len(f[1]))
    f=((),{():1})
    for g in F:f=weighted_join_sum(f,g)
    assert f[0]==()
    return f[1].get((),0),peak
def branched(name,S,cells,terminal):
    # A cubic skeleton is cyclic and every cell has a private 3-cut terminal ring.
    # Each six-port cell splits first 3 ports into distinct skeleton-edge variables,
    # last 3 into terminal links. All actual endpoint min-cuts recomputed.
    n=V(S);assert len(cells)==n and all(sum(v in e for e in S)==3 for v in range(n))
    E=[];off=[];oo=0;cell_edges=[];terminal_edges=[];tt=[];links=[];internal_ports=[]
    for i,(lab,ee,p) in enumerate(cells):
        off.append(oo);cell_edges.append([(a+oo,b+oo) for a,b in ee]);E+=cell_edges[-1];oo+=V(ee)
    for i in range(n):
        lab,ee,p=terminal;tt.append(oo);terminal_edges.append([(a+oo,b+oo) for a,b in ee]);E+=terminal_edges[-1];oo+=V(ee)
        links.append([(cells[i][2][3+j]+off[i],p[j]+tt[i]) for j in range(3)]);E+=links[-1]
    incidence=[[j for j,e in enumerate(S) if i in e] for i in range(n)]
    for j,(a,b) in enumerate(S):
        ee=(cells[a][2][incidence[a].index(j)]+off[a],cells[b][2][incidence[b].index(j)]+off[b]);E.append(ee);internal_ports.append(ee)
    E=norm(E);C=caps(E);D=dict(zip(E,C))
    for i in range(n):
        U=set(range(tt[i],tt[i]+V(terminal[1])))
        assert sum((a in U)!=(b in U) for a,b in E)==3
    FF=[];local=[];projections=[]
    for i,(lab,ee,p) in enumerate(cells):
        pc=tuple(D[tuple(sorted(internal_ports[j]))] for j in incidence[i])+tuple(D[tuple(sorted(e))] for e in links[i])
        R,pk=relation(ee,tuple(D[e] for e in cell_edges[i]),p,pc)
        Q,_=relation(terminal[1],tuple(D[e] for e in terminal_edges[i]),terminal[2],pc[3:])
        assert len(Q)==36
        A=Counter()
        for row in R:
            if tuple(-x for x in row[3:]) not in Q:continue
            # orient skeleton edges increasing integer vertex labels
            key=tuple(x if S[j][0]==i else -x for j,x in zip(incidence[i],row[:3]))
            A[key]+=1
        assert len(A)==36 and all(sum(x if S[j][0]==i else -x for j,x in zip(incidence[i],key))==0 for key in A)
        FF.append((tuple(incidence[i]),dict(A)))
        local.append((len(R),len(Q),len(A),sum(A.values())))
        projections.append(A)
    count,peak=exact_network_count(FF)
    unweighted,pk2=exact_network_count([(v,{x:1 for x in A}) for v,A in FF])
    assert count>=unweighted
    if n==4:
        # Independent exact 8^6 brute force on K4 skeleton.
        import math
        raw=total=0
        for f in product(vals(4),repeat=len(S)):
            z=math.prod(A.get(tuple(f[j] for j in v),0) for v,A in FF)
            raw+=bool(z);total+=z
        assert raw==unweighted and total==count
    print('branched',name,'skeleton',S,'V,E',V(E),len(E),'safe,danger',C.count(2),C.count(4),
          'genuine3cuts',n,'local(R,Q,projected,joined)',local,'complete skeleton assignments',unweighted,
          'complete port assignments',count,'peak',peak,flush=True)
    if not count:
        print('COUNTEREXAMPLE',E,C,flush=True);raise AssertionError(name)

def main():
    prior782()
    p=petersen();o,po=removed_vertices(p,(0,2));Pv=block('P10-vw',o,po)
    q,qp=removed_edges(p,choose_three(p));Pe=block('P10-3e',q,qp)
    # Core groups vary: 3 ports attached in named cluster vs spread across clusters.
    G=block('G12',ring(3),(0,1,2,4,5,6));G6=block('ring6',ring(6),(0,4,8,12,16,20));G9=block('ring9',ring(9),(0,4,8,12,16,20))
    K4=block('K4-3e',*removed_edges(K(4),(0,2,5)))
    K5=block('K5-3e',*removed_edges(K(5),(0,2,5)))
    # K4 edge puncture is valid only if retained graph has no bridge after assembly.
    J=block('FlowerJ5-3e',*removed_edges(flower(5),choose_three(flower(5))))
    for name,B in [
        ('tri-core-Pv-Pe',[G,Pv,Pe]),
        ('square-alternating',[G,Pv,G6,Pe]),
        ('five-mixed',[G,Pv,G9,Pe,K5]),
        ('six-mixed',[G,Pv,G6,Pe,G9,Pv]),
        ('eight-mixed',[G,Pv,G6,Pe,G9,Pv,G,Pe]),
        ('tri-odd-clique',[G,Pv,K5]),
        ('four-K4-control',[G,Pv,K4,Pe]),
        ('flower-mixed',[G,Pv,J,Pe])]:
        test_cycle(name,B,[(0,1,2) if i%2==0 else (1,2,0) for i in range(len(B))])
    terminal=('G12-terminal',ring(3),(0,1,2))
    sk=K(4)
    branched('K4 prism of terminals',sk,[Pv,Pe,Pv,Pe],terminal)
    prism=norm([(i,(i+1)%3) for i in range(3)]+[(3+i,3+(i+1)%3) for i in range(3)]+[(i,i+3) for i in range(3)])
    branched('triangular-prism terminals',prism,[Pv,Pe,Pv,Pe,Pv,Pe],terminal)
    bip=norm(product(range(3),range(3,6)))
    branched('K3,3 terminals',bip,[Pv,Pe,Pv,Pe,Pv,Pe],terminal)
    punctures={'dot2':(8,16,25),'dot3':(7,10,12),'Loupekine1':(7,13,29),'Loupekine2':(7,21,32),'CelminsSwart1':(2,30,34),'CelminsSwart2':(7,28,32)}
    for name,E in NAMED.items():
        E=norm(E);S=punctures[name];b=block(name+'-3e',*removed_edges(E,S))
        print('puncture',name,S,flush=True)
        test_cycle('named-'+name,[G,Pv,b,Pe])
    print('PASS',flush=True)
if __name__=='__main__':main()
def noreset():
    o,po=removed_vertices(petersen(),(0,2))
    Pv=block('Pv',o,po)
    A=block('K4',*removed_edges(K(4),(0,2,5)))
    B=block('K5',*removed_edges(K(5),(0,2,5)))
    Z={x for x in product(vals(2),repeat=3) if not sum(x)}
    for i,G in enumerate([[Pv,B,B],[Pv,B,B,A],[A,Pv,B,B,Pv],[Pv,B,B]*2,[A,B,B,Pv]*2,[Pv,B,B]*4]):
        pp=[(0,1,2) if j%2==0 else (1,2,0) for j in range(len(G))]
        E,C,T=assemble(G,pp)
        sizes=[sum((x,y) in R for x in Z for y in Z) for R,*_ in T]
        print('small signatures',sizes,flush=True)
        test_cycle('noring'+str(i),G,pp)
noreset()
def orbit91():
    from itertools import permutations
    p=block('Pv',*removed_vertices(petersen(),(0,2)))
    b=block('K5',*removed_edges(K(5),(0,2,5)))
    Z=tuple(x for x in product(vals(2),repeat=3) if not sum(x))
    assert len(Z)==6
    hist=Counter();small=Counter();classes=set()
    for pp in product(tuple(permutations(range(3))),repeat=3):
        E,C,T=assemble([p,b,b],pp)
        assert 2 in C and 4 in C
        count,_,_,_,relax=full_cycle(T)
        assert 0<count<relax
        hist[count]+=1
        M=tuple(tuple(sum(1<<j for j,y in enumerate(Z) if (x,y) in R) for x in Z) for R,*_ in T)
        assert all(sum(x.bit_count() for x in A)<36 for A in M)
        U=tuple(1<<i for i in range(6))
        for A in M:U=compose(U,A)
        small[sum(bool(x>>i&1) for i,x in enumerate(U))]+=1
        classes.add(U)
    print('orbit',sorted(hist.items()),'small diagonal',sorted(small.items()),'relations',len(classes))
    print("composed rows",sorted(classes))
    assert len(classes)==1 and all(x>>i&1 for i,x in enumerate(next(iter(classes))))
    # Does repeated composition ever lose every diagonal entry?
    seen=set(classes);todo=list(classes)
    while todo:
        X=todo.pop()
        for Y in classes:
            Z0=compose(X,Y)
            if Z0 not in seen:seen.add(Z0);todo.append(Z0)
            assert len(seen)<=20000
    print('semigroup',len(seen),'min diagonal',min(sum(bool(x>>i&1) for i,x in enumerate(U)) for U in seen))
orbit91()

"""Round XCI elementary perturbation and labelled census. Standard library only."""
from collections import deque,Counter
from itertools import combinations,product
from random import Random
import hashlib
rng=Random(890017)

def norm(E):return tuple(sorted(tuple(sorted(e)) for e in E))
def vertices(E):return 1+max((max(e) for e in E),default=-1)

def capflow(n,arcs,s,t,limit):
    # standard integral augmenting paths with independent residual reverse arcs
    A=[[] for _ in range(n)]; idx=[]
    for u,v,c in arcs:
        if u==v:idx.append(None);continue
        p=len(A[u]);q=len(A[v]);A[u].append([v,c,q]);A[v].append([u,0,p]);idx.append((u,p,c))
    count=0
    while count<limit:
        prev=[None]*n;prev[s]=(-1,-1);Q=deque([s])
        while Q and prev[t] is None:
            u=Q.popleft()
            for j,(v,c,r) in enumerate(A[u]):
                if c and prev[v] is None:prev[v]=(u,j);Q.append(v)
        if prev[t] is None:break
        d=limit-count;v=t
        while v!=s:
            u,j=prev[v];d=min(d,A[u][j][1]);v=u
        v=t
        while v!=s:
            u,j=prev[v];r=A[u][j][2];A[u][j][1]-=d;A[v][r][1]+=d;v=u
        count+=d
    return count,[c-A[u][p][1] if it else 0 for it in idx for u,p,c in [it or (0,0,0)]]

def capacities(E):
    n=vertices(E);arcs=[e+(1,) for a,b in E if a!=b for e in ((a,b),(b,a))]
    cache={}
    for u,v in E:
        if u==v:continue
        if (u,v) not in cache:
            cache[u,v]=capflow(n,arcs,u,v,4)[0]
    if any(v<2 for v in cache.values()):return None
    return [2 if u==v or cache[u,v]>=4 else 4 for u,v in E]

def verify(E,C,f):
    assert len(E)==len(f) and all(0<abs(x)<=c for x,c in zip(f,C))
    d=[0]*vertices(E)
    for (u,v),x in zip(E,f):d[u]+=x;d[v]-=x
    assert not any(d)

def balanced_orientation(E):
    n=vertices(E);d=[0]*n
    for u,v in E:d[u]+=1;d[v]+=1
    odd=[i for i in range(n) if d[i]%2];rng.shuffle(odd)
    EE=list(E)+list(zip(odd[::2],odd[1::2]));A=[[] for _ in range(n)]
    for k,(u,v) in enumerate(EE):A[u].append(k);A[v].append(k)
    for a in A:rng.shuffle(a)
    used=set();sign=[1]*len(EE)
    for s in range(n):
        u=s
        while A[u]:
            i=A[u].pop()
            if i in used:continue
            used.add(i);a,b=EE[i]
            if a==u:sign[i]=1;u=b
            else:sign[i]=-1;u=a
    assert len(used)==len(EE)
    return sign[:len(E)]

def orientation_flow(E,C,sign):
    n=vertices(E);d=[0]*n;A=[]
    for (u,v),c,s in zip(E,C,sign):
        if s<0:u,v=v,u
        A.append((u,v,c-1));d[u]+=1;d[v]-=1
    # supplementary current from negative base divergence to positive
    need=sum(x for x in d if x>0)
    A += [(n,v,-x) for v,x in enumerate(d) if x<0]+[(v,n+1,x) for v,x in enumerate(d) if x>0]
    val,z=capflow(n+2,A,n,n+1,need)
    if val!=need:return None
    f=[s*(1+x) for s,x in zip(sign,z)]
    verify(E,C,f);return f

def exact(E,C,max_nodes=200000,fixed=None):
    n=vertices(E);inc=[[] for _ in range(n)];dom=[]
    for i,((u,v),c) in enumerate(zip(E,C)):
        if u==v:dom.append((1,));continue
        inc[u].append((i,1));inc[v].append((i,-1));dom.append(tuple(range(-c,0))+tuple(range(1,c+1)))
    if fixed is None:
        for i,((u,v),c) in enumerate(zip(E,C)):
            if u!=v:dom[i]=tuple(range(1,c+1));break
    else:
        for i,x in fixed.items():
            assert x in dom[i];dom[i]=(x,)
    def sums(d):
        s={0}
        for a in d:s={x+y for x in s for y in a}
        return s
    nodes=0
    def propagate(D,queue):
        Q=deque(queue);listed=set(queue)
        while Q:
            v=Q.popleft();listed.remove(v);items=inc[v]
            for i,si in items:
                vals=sums([[sj*x for x in D[j]] for j,sj in items if i!=j])
                r=tuple(x for x in D[i] if -si*x in vals)
                if not r:return False
                if r!=D[i]:
                    D[i]=r
                    for w in E[i]:
                        if w!=v and w not in listed:listed.add(w);Q.append(w)
        return True
    def dfs(D,Q):
        nonlocal nodes
        nodes+=1
        if nodes>max_nodes:raise TimeoutError
        if not propagate(D,Q):return None
        rem=[i for i,d in enumerate(D) if len(d)>1]
        if not rem:return [a[0] for a in D]
        i=min(rem,key=lambda i:(len(D[i]),sum(len(D[j]) for v in E[i] for j,_ in inc[v] if len(D[j])>1),i))
        for x in sorted(D[i],key=lambda x:(abs(x),x)):
            D1=D[:];D1[i]=(x,)
            sol=dfs(D1,list(E[i]))
            if sol is not None:return sol
        return None
    try:r=dfs(dom,list(range(n)))
    except TimeoutError:return 'capped',nodes
    if r is not None:verify(E,C,r)
    return r,nodes

def petersen():
    return norm([(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])
def flower(n):
    E=[]
    for i in range(n):
        E += [(4*i,4*i+j) for j in (1,2,3)]
        E.append((4*i+1,4*((i+1)%n)+1))
        if i<n-1:E += [(4*i+2,4*(i+1)+2),(4*i+3,4*(i+1)+3)]
        else:E += [(4*i+2,3),(4*i+3,2)]
    return norm(E)
def K(n):return norm(combinations(range(n),2))
def G12():
    E=[(a+4*i,b+4*i) for i in range(3) for a,b in K(4)]
    # pairwise two disjoint cross edges connecting each cluster, each vertex one cross edge
    E += [(0,4),(1,5),(6,8),(7,9),(10,2),(11,3)]
    return norm(E)



NAMED={'Petersen': [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], 'dot2': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 13], [9, 10], [9, 14], [10, 15], [11, 12], [11, 16], [12, 17], [13, 15], [13, 16], [14, 16], [14, 17], [15, 17]], 'dot3': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 11], [6, 16], [8, 12], [8, 13], [9, 10], [9, 14], [10, 11], [10, 15], [11, 12], [12, 17], [13, 15], [13, 16], [14, 16], [14, 17], [15, 17]], 'Loupekine1': [[0, 1], [0, 2], [0, 3], [1, 16], [1, 21], [2, 18], [2, 20], [3, 17], [3, 19], [4, 10], [4, 12], [4, 14], [5, 11], [5, 13], [5, 15], [6, 9], [6, 12], [6, 15], [7, 8], [7, 13], [7, 14], [8, 10], [8, 16], [9, 11], [9, 16], [10, 17], [11, 18], [12, 18], [13, 17], [14, 20], [15, 19], [19, 21], [20, 21]], 'Loupekine2': [[0, 1], [0, 2], [0, 3], [1, 16], [1, 21], [2, 18], [2, 20], [3, 17], [3, 19], [4, 8], [4, 10], [4, 14], [5, 9], [5, 11], [5, 15], [6, 7], [6, 12], [6, 15], [7, 13], [7, 14], [8, 13], [8, 16], [9, 12], [9, 16], [10, 11], [10, 17], [11, 18], [12, 18], [13, 17], [14, 20], [15, 19], [19, 21], [20, 21]], 'CelminsSwart1': [[0, 1], [0, 2], [0, 3], [1, 23], [1, 25], [2, 21], [2, 24], [3, 20], [3, 22], [4, 8], [4, 12], [4, 14], [5, 6], [5, 8], [5, 13], [6, 9], [6, 14], [7, 10], [7, 11], [7, 15], [8, 18], [9, 10], [9, 18], [10, 17], [11, 19], [11, 22], [12, 13], [12, 25], [13, 21], [14, 21], [15, 16], [15, 20], [16, 17], [16, 22], [17, 23], [18, 23], [19, 20], [19, 24], [24, 25]], 'CelminsSwart2': [[0, 1], [0, 2], [0, 3], [1, 21], [1, 25], [2, 22], [2, 23], [3, 20], [3, 24], [4, 5], [4, 6], [4, 9], [5, 13], [5, 16], [6, 12], [6, 17], [7, 8], [7, 11], [7, 17], [8, 12], [8, 19], [9, 10], [9, 14], [10, 11], [10, 16], [11, 18], [12, 15], [13, 14], [13, 15], [14, 23], [15, 20], [16, 21], [17, 20], [18, 19], [18, 21], [19, 22], [22, 25], [23, 24], [24, 25]], 'G52a': [[0, 1], [0, 4], [0, 39], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 16], [4, 6], [4, 7], [5, 7], [5, 17], [6, 8], [8, 9], [8, 12], [9, 10], [9, 13], [10, 11], [10, 14], [11, 15], [11, 31], [12, 14], [12, 15], [13, 15], [13, 16], [14, 45], [16, 51], [17, 18], [17, 21], [18, 19], [18, 22], [19, 20], [19, 23], [20, 24], [20, 33], [21, 23], [21, 24], [22, 24], [22, 34], [23, 25], [25, 26], [25, 29], [26, 27], [26, 30], [27, 28], [27, 31], [28, 32], [28, 48], [29, 31], [29, 32], [30, 32], [30, 33], [33, 51], [34, 35], [34, 38], [35, 36], [35, 39], [36, 37], [36, 40], [37, 41], [37, 50], [38, 40], [38, 41], [39, 41], [40, 42], [42, 43], [42, 46], [43, 44], [43, 47], [44, 45], [44, 48], [45, 49], [46, 48], [46, 49], [47, 49], [47, 50], [50, 51]], 'G52b': [[0, 1], [0, 4], [0, 39], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 16], [4, 6], [4, 7], [5, 7], [5, 17], [6, 8], [8, 9], [8, 12], [9, 10], [9, 13], [10, 11], [10, 14], [11, 15], [11, 31], [12, 14], [12, 15], [13, 15], [13, 16], [14, 45], [16, 51], [17, 18], [17, 21], [18, 19], [18, 22], [19, 20], [19, 23], [20, 24], [20, 33], [21, 23], [21, 24], [22, 24], [22, 48], [23, 25], [25, 26], [25, 29], [26, 27], [26, 30], [27, 28], [27, 31], [28, 32], [28, 34], [29, 31], [29, 32], [30, 32], [30, 33], [33, 51], [34, 35], [34, 38], [35, 36], [35, 39], [36, 37], [36, 40], [37, 41], [37, 50], [38, 40], [38, 41], [39, 41], [40, 42], [42, 43], [42, 46], [43, 44], [43, 47], [44, 45], [44, 48], [45, 49], [46, 48], [46, 49], [47, 49], [47, 50], [50, 51]], 'SzekeresPositive': [[0, 1], [0, 2], [0, 3], [1, 46], [1, 47], [2, 45], [2, 48], [3, 44], [3, 49], [4, 5], [4, 6], [4, 8], [5, 13], [5, 14], [6, 11], [6, 15], [7, 9], [7, 42], [7, 43], [8, 9], [8, 12], [9, 18], [10, 17], [10, 34], [10, 35], [11, 12], [11, 18], [12, 16], [13, 17], [13, 21], [14, 20], [14, 22], [15, 16], [15, 19], [16, 28], [17, 30], [18, 28], [19, 27], [19, 32], [20, 21], [20, 30], [21, 33], [22, 23], [22, 33], [23, 24], [23, 31], [24, 25], [24, 29], [25, 26], [25, 32], [26, 27], [26, 31], [27, 29], [28, 36], [29, 37], [30, 38], [31, 39], [32, 39], [33, 38], [34, 37], [34, 40], [35, 36], [35, 41], [36, 47], [37, 46], [38, 45], [39, 44], [40, 41], [40, 47], [41, 46], [42, 45], [42, 49], [43, 44], [43, 48], [48, 49]], 'P10dotBlanusa1': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 16], [9, 10], [9, 13], [10, 14], [11, 15], [11, 17], [12, 14], [12, 15], [13, 15], [13, 19], [14, 24], [16, 20], [16, 21], [17, 18], [17, 22], [18, 19], [18, 23], [19, 20], [20, 25], [21, 23], [21, 24], [22, 24], [22, 25], [23, 25]], 'P10dotBlanusa2': [[0, 1], [0, 4], [0, 8], [1, 2], [1, 5], [2, 3], [2, 6], [3, 7], [3, 9], [4, 6], [4, 7], [5, 7], [5, 10], [6, 11], [8, 12], [8, 16], [9, 10], [9, 13], [10, 14], [11, 15], [11, 17], [12, 14], [12, 15], [13, 15], [13, 18], [14, 19], [16, 20], [16, 21], [17, 18], [17, 22], [18, 23], [19, 20], [19, 24], [20, 25], [21, 23], [21, 24], [22, 24], [22, 25], [23, 25]]}
MOD5={'Petersen': [2, 2, 1, 1, 1, 4, 2, 2, 2, 4, 2, 4, 4, 2, 4], 'dot2': [1, 3, 1, 2, 4, 1, 1, 2, 4, 1, 2, 1, 3, 2, 3, 3, 3, 1, 1, 1, 1, 4, 1, 2, 2, 4, 2], 'dot3': [4, 4, 2, 3, 1, 1, 2, 4, 2, 2, 2, 4, 2, 4, 3, 4, 1, 1, 4, 2, 1, 4, 2, 2, 4, 2, 4], 'Loupekine1': [4, 3, 3, 2, 2, 1, 2, 1, 2, 4, 2, 4, 4, 2, 4, 3, 4, 3, 3, 4, 3, 4, 4, 4, 4, 3, 3, 1, 1, 2, 2, 4, 4], 'Loupekine2': [4, 4, 2, 3, 1, 1, 3, 3, 4, 1, 2, 2, 2, 4, 4, 3, 3, 4, 1, 2, 3, 3, 3, 4, 4, 3, 3, 1, 4, 4, 3, 2, 2], 'CelminsSwart1': [3, 4, 3, 4, 4, 3, 1, 1, 2, 2, 1, 2, 2, 4, 4, 3, 4, 1, 3, 1, 1, 1, 2, 2, 2, 1, 2, 4, 1, 1, 3, 3, 1, 2, 3, 3, 1, 1, 2], 'CelminsSwart2': [1, 3, 1, 4, 2, 2, 1, 3, 3, 1, 1, 3, 2, 4, 4, 2, 4, 4, 2, 3, 1, 1, 2, 3, 3, 2, 2, 1, 1, 3, 3, 2, 4, 3, 4, 4, 1, 4, 2], 'G52a': [3, 1, 1, 4, 4, 3, 1, 4, 4, 3, 3, 3, 1, 4, 2, 2, 3, 4, 2, 1, 4, 3, 3, 4, 2, 2, 4, 1, 4, 2, 3, 1, 4, 4, 3, 1, 4, 3, 4, 2, 3, 4, 4, 1, 3, 2, 4, 3, 4, 3, 1, 1, 2, 3, 4, 3, 3, 1, 4, 4, 2, 2, 2, 1, 2, 1, 4, 2, 1, 3, 4, 2, 3, 4, 3, 4, 4, 1], 'G52b': [1, 3, 1, 3, 3, 1, 2, 4, 2, 1, 2, 4, 4, 3, 4, 4, 1, 3, 4, 2, 1, 3, 1, 3, 1, 2, 3, 4, 1, 3, 2, 4, 4, 3, 3, 1, 4, 4, 3, 1, 2, 3, 4, 4, 4, 3, 1, 1, 2, 1, 3, 1, 3, 4, 3, 4, 2, 1, 1, 1, 2, 4, 3, 1, 2, 4, 3, 1, 4, 4, 3, 1, 1, 3, 3, 1, 3, 2], 'SzekeresPositive': [3, 1, 1, 2, 1, 4, 2, 2, 4, 4, 4, 2, 2, 2, 1, 3, 2, 1, 2, 4, 3, 1, 1, 1, 3, 3, 3, 1, 3, 4, 1, 1, 1, 2, 2, 4, 4, 3, 4, 4, 2, 3, 2, 4, 4, 3, 1, 3, 4, 2, 1, 3, 4, 1, 2, 1, 1, 1, 2, 2, 4, 2, 1, 3, 4, 3, 2, 3, 1, 4, 3, 3, 1, 1, 3], 'P10dotBlanusa1': [1, 2, 2, 3, 3, 1, 2, 3, 3, 4, 3, 4, 4, 1, 1, 1, 2, 1, 1, 3, 3, 2, 4, 3, 3, 3, 4, 2, 4, 4, 1, 3, 4, 3, 3, 4, 3, 1, 1], 'P10dotBlanusa2': [1, 2, 2, 2, 4, 1, 1, 3, 3, 1, 1, 1, 3, 2, 1, 1, 1, 2, 4, 3, 4, 3, 3, 4, 3, 2, 4, 2, 1, 3, 4, 3, 4, 2, 3, 4, 2, 1, 2]}
def lift_mod5(E,C,r):
    n=vertices(E);d=[0]*n;A=[]
    assert all(1<=x<=4 for x in r)
    for (u,v),x in zip(E,r):d[u]+=x;d[v]-=x;A.append((u,v,1))
    assert all(x%5==0 for x in d)
    A += [(n,v,x//5) for v,x in enumerate(d) if x>0]+[(v,n+1,-x//5) for v,x in enumerate(d) if x<0]
    need=sum(x//5 for x in d if x>0)
    val,z=capflow(n+2,A,n,n+1,need)
    assert val==need
    f=[x-5*y for x,y in zip(r,z)]
    verify(E,C,f);return f
def protected_without_core(E,C):
    # Removing any edge of local edge connectivity <4 in the current
    # protected-edge graph cannot remove an edge in a 4-EC subgraph.
    # At termination every nontrivial connected component is 4-EC:
    # any cut of size 1..3 would have some crossing edge with small local cut.
    P=[e for e,c in zip(E,C) if c==2]
    original=len(P)
    while P:
        n=vertices(E)
        arcs=[(a,b,1) for u,v in P if u!=v for a,b in [(u,v),(v,u)]]
        ok={}
        for u,v in P:
            if u!=v and (u,v) not in ok:ok[u,v]=capflow(n,arcs,u,v,4)[0]>=4
        R=[e for e in P if e[0]==e[1] or ok[e]]
        if len(R)==len(P):break
        P=R
    return original-len(P)

def augment(E,F):
    return norm(list(E)+list(F))

# XCI: fixed separate randomness for assembly and witness search.
rng=Random(910131)
buildrng=Random(910073)

def odd_count(E,n=None):
    if n is None:n=vertices(E)
    d=[0]*n
    for u,v in E:d[u]+=1;d[v]+=1
    return sum(x%2 for x in d)

def caps3(E):
    n=vertices(E)
    arcs=[(a,b,1) for u,v in E if u!=v for a,b in [(u,v),(v,u)]]
    cache={e:capflow(n,arcs,e[0],e[1],4)[0] for e in sorted(set(E)) if e[0]!=e[1]}
    if any(v<3 for v in cache.values()):return None
    return [2 if u==v or cache[u,v]>=4 else 4 for u,v in E]

def brute3(E,n):
    danger=set()
    for S in range(1,1<<(n-1)):
        cross=[i for i,(u,v) in enumerate(E) if ((S>>u)^(S>>v))&1]
        if 0<len(cross)<3:return None
        if len(cross)==3:danger.update(cross)
    return [4 if i in danger else 2 for i in range(len(E))]

def expand_vertex(E,v,G,ports):
    n=vertices(E);m=vertices(G);deg=sum(v in e for e in E)
    assert deg==len(ports)==len(set(ports)) and len(ports)<=m
    # Identify old vertex v with first core vertex; append others.
    portmap=[v]+list(range(n,n+m-1))
    L=[];oldmap={};i=0
    for e in E:
        a,b=e
        if v==a:a=portmap[ports[i]];i+=1
        elif v==b:b=portmap[ports[i]];i+=1
        p=tuple(sorted((a,b)));oldmap[p]=(e,1 if a<=b else -1);L.append(p)
    assert i==deg
    L.extend((portmap[a],portmap[b]) for a,b in G)
    return norm(L),oldmap

def g12odd():
    # Two disjoint chords absent from the 4regular JLPT graph.
    G=G12();A=[e for e in combinations(range(12),2) if e not in G]
    B=next((e,f) for e,f in combinations(A,2) if len(set(e+f))==4)
    return augment(G,B)

def snark_core_sum(E,v,G,ports):
    # Exact 3-sum: add a degree-three temporary port z to G, then delete
    # z and cubic vertex v; retained graph equals vertex expansion by G.
    assert sum(v in e for e in E)==3 and len(ports)==3
    return expand_vertex(E,v,G,ports)

def core5():
    # 5regular K5,5: every nontrivial cut has >=5 crossing edges.
    return norm((u,v) for u in range(5) for v in range(5,10))

def cases91():
    bases={name:norm(NAMED[name]) for name in ['Petersen','dot2','dot3','Loupekine1','Loupekine2','CelminsSwart1','CelminsSwart2','G52a','G52b','P10dotBlanusa1','P10dotBlanusa2']}
    bases['FlowerJ5']=flower(5)
    cases=[]
    for name,E in bases.items():
        # Pure cubic snarks become genuinely mixed by K4/K5/G12 expansion;
        # triangle expansion tested on a fixed added-chord mixed host.
        for typ,core in [('triangle',K(3)),('K4',K(4)),('K5',K(5)),('G12',G12())]:
            H=E
            if typ=='triangle':
                a,b=next(e for e in combinations(range(vertices(E)),2) if e not in E)
                H=augment(E,[(a,b)])
            candidates=[v for v in range(vertices(H)) if sum(v in e for e in H)==3]
            for v in candidates if vertices(E)<=26 else candidates[::4]:
                p=tuple(buildrng.sample(range(vertices(core)),3))
                F,oldmap=expand_vertex(H,v,core,p)
                cases.append((name+'-expand-'+typ+'-'+str(v),F,name,E,oldmap))
        for typ,G in [('K6',K(6)),('K55',core5()),('G12odd',g12odd())]:
            C=caps3(G);assert C and all(c==2 for c in C) and odd_count(G)>=4
            if typ=='K55':
                D=[sum(v in e for e in G) for v in range(vertices(G))]
                assert set(D)=={5}
                for S in range(1,1<<(vertices(G)-1)):
                    assert sum(((S>>u)^(S>>v))&1 for u,v in G)>=5
            v=buildrng.randrange(vertices(E));p=buildrng.sample(range(vertices(G)),3)
            F,mp=snark_core_sum(E,v,G,p)
            cases.append((name+'-3sum-'+typ,F,name,E,mp))
    return cases

def seeded91(E,C,name,base,oldmap):
    if name not in MOD5:return None
    for mult in (1,2,3,4):
        f0=lift_mod5(base,[4]*len(base),[(mult*x)%5 for x in MOD5[name]])
        sig0={e:1 if x>0 else -1 for e,x in zip(base,f0)}
        sig={e:sig0[e0]*z for e,(e0,z) in oldmap.items() if e0 in sig0}
        for j in range(96):
            signs=balanced_orientation(E)
            for i,e in enumerate(E):
                if e in sig and (j<48 or rng.randrange(10)>0):signs[i]=sig[e]
            f=orientation_flow(E,C,signs)
            if f is not None:return f
    return None

def test91(name,E,base_name=None,base=None,oldmap=None,C=None):
    if C is None:C=caps3(E)
    if C is None or not (2 in C and 4 in C) or odd_count(E)<4:return None
    if vertices(E)<=12:assert C==brute3(E,vertices(E))
    P=protected_without_core(E,C)
    f=None
    for j in range(50):
        f=orientation_flow(E,C,balanced_orientation(E))
        if f is not None:break
    if f is None and base_name is not None:f=seeded91(E,C,base_name,base,oldmap)
    nodes=0
    if f is None:f,nodes=exact(E,C,max_nodes=3000)
    if f is None:
        print('COUNTEREXAMPLE',name,E,C,flush=True);raise AssertionError(name)
    if f=='capped':
        print('CAPPED',name,E,C,flush=True);raise AssertionError(('capped',name))
    verify(E,C,f)
    return C,P,odd_count(E),tuple(f),nodes

def census91():
    # Complete finite sweep of 4 marked parallel-bundle multiplicities
    # 1..5 on each of four 3-connected skeletons. This is a restricted
    # labelled census, NOT every multigraph of order 6 or 7.
    for name,E in [('K33',norm((u,v) for u in range(3) for v in range(3,6))),
                   ('prism6',norm([(i,(i+1)%3) for i in range(3)]+[(i+3,(i+1)%3+3) for i in range(3)]+[(i,i+3) for i in range(3)])),
                   ('wheel7',norm([(i,(i+1)%6) for i in range(6)]+[(i,6) for i in range(6)])),
                   ('K34',norm((u,v) for u in range(3) for v in range(3,7)))]:
        assert caps3(E) is not None
        # Vary disjoint and adjacent bundle endpoints, and all multiplicities.
        marked=[E[i] for i in sorted(set([0,1,len(E)//2,len(E)-1]))]
        assert len(marked)==4
        for a in product(range(1,6),repeat=4):
            H=augment(E,[e for e,m in zip(marked,a) for _ in range(m-1)])
            yield name+'-'+''.join(map(str,a)),H

def run91():
    counts=Counter();dig=hashlib.sha256();seen=set()
    for name,E,bn,B,mp in cases91():
        counts['perturb_generated']+=1
        z=test91(name,E,bn,B,mp)
        if z is None:counts['perturb_filtered']+=1;continue
        C,P,o,f,nodes=z
        counts['perturb_certified']+=1
        counts['protected']+=C.count(2);counts['outside']+=P
        counts['outside_graphs']+=int(P>0);counts['exact_nodes']+=nodes
        counts['type_'+name.split('-')[-2] if '-expand-' in name else 'type_'+name.split('-')[-1]]+=1
        dig.update(repr((name,E,C,P,o,f)).encode())
    for name,E in census91():
        counts['census_generated']+=1
        C=brute3(E,vertices(E));assert C==caps3(E)
        if E in seen:counts['census_duplicate']+=1;continue
        seen.add(E)
        z=test91(name,E,C=C)
        if z is None:counts['census_filtered']+=1;continue
        C,P,o,f,nodes=z
        counts['census_certified']+=1
        counts['protected']+=C.count(2);counts['outside']+=P
        counts['outside_graphs']+=int(P>0);counts['exact_nodes']+=nodes
        dig.update(repr((name,E,C,P,o,f)).encode())
    assert counts['perturb_certified']==counts['perturb_generated']==976
    assert counts['census_certified']==1632 and counts['census_generated']==2500
    assert counts['outside']==6356
    assert dig.hexdigest()=='47dee2018fda7d88bd39cb5bdd1dab4552b0d4764e13074fadc807d1e0ceb0b8'
    print('HYBRID XCI',dict(sorted(counts.items())),dig.hexdigest(),flush=True)
if __name__=='__main__':run91()

# Round XCI exact planar tension probe; Python stdlib only.
import random,itertools,heapq,collections
rng=random.Random(91091)
def norm(E):return tuple(sorted(set(tuple(sorted(e)) for e in E)))
def graph_meta(n,E):
 A=[set() for _ in range(n)]
 for u,v in E:
  assert u!=v
  A[u].add(v);A[v].add(u)
 W={(u,v):4 if A[u]&A[v] else 2 for u,v in E}
 return A,W
def check(n,E,x):
 A,W=graph_meta(n,E)
 assert len(x)==n and all(0<abs(x[u]-x[v])<=W[u,v] for u,v in E)
 return (sum(w==2 for w in W.values()),sum(w==4 for w in W.values()),max(x)-min(x))
def solve(n,E,span=None,nodecap=1000000,pin=None):
 # Exact integer-domain CSP. For unrestricted case, global translation
 # places one root per connected component at zero, with finite allowed
 # ranges from weighted shortest paths. Reflection fixes one neighbor sign.
 A,W=graph_meta(n,E);AD=[[] for _ in range(n)]
 for (u,v),w in W.items():AD[u].append((v,w));AD[v].append((u,w))
 if pin:
  a,b,d=pin
  for u,v in [(a,b),(b,a)]:AD[u]=[(q,-d if q==v else w) for q,w in AD[u]]
 if span is not None:
  # Fix only one arbitrary root? For bounded [0,span], translation to
  # root zero can lose solutions. Keep all labels; global reflection
  # root value <= floor(span/2) without loss.
  off=0;B=span;nD=[(1<<(span+1))-1]*n
  if n:nD[0]&=(1<<(span//2+1))-1
  if pin:
   a,b,d=pin;AD[a]=[(v,w) for v,w in AD[a]]
 else:
  off=4*(n-1);B=2*off;nD=[0]*n;seen=set()
  for r in range(n):
   if r in seen:continue
   D={r:0};Q=[(0,r)]
   while Q:
    d,u=heapq.heappop(Q)
    if D[u]!=d:continue
    for v,w in AD[u]:
     t=d+abs(w)
     if t<D.get(v,10**12):D[v]=t;heapq.heappush(Q,(t,v))
   seen.update(D)
   for u,d in D.items():nD[u]=((1<<(2*d+1))-1)<<(off-d)
   if AD[r]:
    v,w=AD[r][0];nD[v]&=((1<<abs(w))-1)<<(off+1)
 full=(1<<(B+1))-1
 # AC-3 edge relation via dilation (exclude zero difference).
 def support(D,w):
  R=0
  for d in ([abs(w)] if w<0 else range(1,w+1)):R|=(D<<d)|(D>>d)
  return R&full
 nodes=0;dead=set()
 def dfs(D,queue):
  nonlocal nodes
  nodes+=1
  if nodes>nodecap:return 'capped'
  # initial singleton and shrinking domains propagate to all neighbors.
  queue=list(queue)
  while queue:
   u=queue.pop()
   for v,w in AD[u]:
    z=D[v]&support(D[u],w)
    if z==D[v]:continue
    if not z:return None
    D[v]=z;queue.append(v)
  if all(x.bit_count()==1 for x in D):
   return [x.bit_length()-1-off for x in D]
  key=tuple(D)
  if key in dead:return None
  u=min((i for i,x in enumerate(D) if x.bit_count()>1),key=lambda i:(D[i].bit_count(),-sum(D[v].bit_count()==1 for v,w in AD[i]),-len(AD[i]),i))
  vals=[];x=D[u]
  while x:
   b=x&-x;x-=b;vals.append(b)
  # least constraining candidate and closer to anchor.
  vals.sort(key=lambda b:(-sum((D[v]&support(b,w)).bit_count() for v,w in AD[u]),abs(b.bit_length()-1-off),b))
  for b in vals:
   DD=D.copy();DD[u]=b
   z=dfs(DD,[u])
   if z is not None:return z
  dead.add(key)
  return None
 x=dfs(nD,range(n))
 if isinstance(x,list):
  check(n,E,x)
  if pin:assert abs(x[pin[0]]-x[pin[1]])==pin[2]
 return x,nodes


def wheel_grid(rows,cols,mode):
 # Start from an explicitly embedded rectangular grid of disks. The wheel
 # rim ports lie in cyclic side order N,E,S,W. Disjoint corridor segments
 # join monotonic opposite side lists (the reverse cyclic order).
 # Wheels carry odd rim cycles of length 5,7,9,...; adjacent disks may glue
 # ports (one per corridor in mode=0/1) to interlock the odd cycles.
 # Parallel corridors with distinct endpoints give genuinely cyclic coupling.
 n=0; E=[]; R={}; wheels=[]; glues=[]
 for i in range(rows):
  for j in range(cols):
   k=rng.choice([5,7,9]); sizes=[1]*4
   for _ in range(k-4):sizes[rng.randrange(4)]+=1
   rim=list(range(n,n+k)); hub=n+k;n+=k+1;wheels.append(tuple(rim+[hub]))
   E.extend((rim[t],rim[(t+1)%k]) for t in range(k));E.extend((hub,v) for v in rim)
   a=0;ports=[]
   for s in sizes:ports.append(rim[a:a+s]);a+=s
   R[i,j]=ports
 for i,j in R:
  for di,dj,s,t in [(0,1,1,3),(1,0,2,0)]:
   other=(i+di,j+dj)
   if other not in R:continue
   P,Q=R[i,j][s],R[other][t][::-1]
   k=rng.randint(1,min(len(P),len(Q)))
   P=sorted(rng.sample(P,k),key=P.index);Q=sorted(rng.sample(Q,k),key=Q.index)
   for h,(u,v) in enumerate(zip(P,Q)):
    if h==0 and mode in (0,1) and rng.random()<(0.35 if mode==0 else 0.7):glues.append((u,v))
    else:E.append((u,v))
 # Gluing contracts a planar corridor edge, preserving planarity. Ports
 # are uniquely assigned to sides, so disjoint contractions, no wheel
 # collapses. The leftover corridors are actual nontriangle interfaces
 # except when contraction creates a triangle, which is recalculated.
 P=list(range(n))
 for u,v in glues:
  assert P[u]==u and P[v]==v;P[v]=u
 ids={v:i for i,v in enumerate(sorted(set(P)))}; I=[ids[v] for v in P]
 E=norm((I[u],I[v]) for u,v in E);assert all(u!=v for u,v in E)
 W=[tuple(I[v] for v in w) for w in wheels]
 assert all(len(set(w))==len(w) for w in W)
 return len(ids),E,W

def oddwheel_check(n,E,W):
 A,cap=graph_meta(n,E)
 for w in W:
  R,h=w[:-1],w[-1];assert len(R)%2 and len(R)>=5
  for u,v in zip(R,R[1:]+R[:1]):
   assert v in A[u] and h in A[u] and cap[tuple(sorted((u,v)))]==4
 # odd wheels force >=4 colors: hub excludes one, rim then cannot 2-color.
 # Planarity by embedding above supplies <=4.
 return sum(w==2 for w in cap.values()),sum(w==4 for w in cap.values())

def grid_triang_interlock(r,c):
 # Start from square lattice embedding, insert diagonals in arbitrary
 # faces, and add a center joined to all 4 corners inside other faces.
 # For a chosen checkerboard pair of adjacent faces, first contract a
 # common boundary vertex into the odd constructed wheels via 5/7 rim
 # subdivision: each independent rim edge subdivided BEFORE adding hub.
 # Simpler: wheel neighborhoods arise from embedded face disks; grid
 # edges serve as global coupling and all shared rim boundary sectors.
 n=r*c;v=lambda i,j:i*c+j
 E=[(v(i,j),v(i+1,j)) for i in range(r-1) for j in range(c)]+[(v(i,j),v(i,j+1)) for i in range(r) for j in range(c-1)]
 splits={}
 # Mark grid edges to subdivide, 0 or 1 insertion on each.
 for e in norm(E):
  if rng.random()<.34:splits[e]=n;n+=1
 E2=[]
 for a,b in E:
  e=tuple(sorted((a,b)))
  if e in splits:E2.extend([(a,splits[e]),(splits[e],b)])
  else:E2.append((a,b))
 W=[]
 for i in range(r-1):
  for j in range(c-1):
   corners=[v(i,j),v(i+1,j),v(i+1,j+1),v(i,j+1)]
   R=[]
   for a,b in zip(corners,corners[1:]+corners[:1]):
    R.append(a)
    e=tuple(sorted((a,b)))
    if e in splits:R.append(splits[e])
   # Adjacent wheel rims now genuinely share entire boundary portions.
   if len(R)%2 and rng.random()<.85:
    h=n;n+=1;E2.extend((h,u) for u in R);W.append(tuple(R+[h]))
 # leave even and some odd cells open, producing clean corridors.
 return n,norm(E2),W


def g1_equal_contacts(E):
 # Local 3-color obstruction with boundary colors all 0, exact exhaustive
 # 3^12 internal assignments, using MRV and neighbor-color pruning.
 A,_=graph_meta(15,E);C={0:0,1:0,2:0}
 def rec():
  if len(C)==15:return True
  D={i:set(range(3))-{C[j] for j in A[i] if j in C} for i in range(15) if i not in C}
  i=min(D,key=lambda x:(len(D[x]),x))
  for c in sorted(D[i]):
   C[i]=c
   if rec():return True
   del C[i]
  return False
 return rec()

def steinberg():
 E1=norm((ord(s[0])-97,ord(s[1])-97) for s in
    'af ag fg be bd de ch ci hi ef gh fk ek gl hl dj ij kn lo jm mn mo no'.split())
 assert not g1_equal_contacts(E1)  # actual local obstruction at topological contacts
 def glue(E,n,base_edges,N,contacts):
  E=list(E);assert len(contacts)==3
  f=dict(enumerate(contacts))
  for i in range(3,N):f[i]=n;n+=1
  E+= [(f[a],f[b]) for a,b in base_edges]
  return norm(E),n
 E2=norm([(3,4),(4,5),(3,5)]);n2=6
 for C in [(3,0,1),(4,1,2),(5,2,0)]:
  E2,n2=glue(E2,n2,E1,15,C)
 # G labels a,b,c,c',d,e,f,d',e',f' are 0..9.
 E=norm([(0,1),(0,5),(0,8),(1,2),(1,3),(2,3),(4,5),(4,6),(5,6),(7,8),(7,9),(8,9)])
 n=10
 for C in [(0,2,4),(0,2,6),(0,3,7),(0,3,9)]:
  E,n=glue(E,n,E2,n2,C)
 return n,E

def cycles_len(n,E,k):
 A,_=graph_meta(n,E);ans=0
 def rec(v,start,path):
  nonlocal ans
  if len(path)==k:
   ans+=start in A[v];return
  for u in A[v]:
   if u>start and u not in path:rec(u,start,path+(u,))
 for u in range(n):rec(u,u,(u,))
 return ans//2



# Planarity-preserving edge and vertex amalgam.
def glue_edge(n,E,N,F,e,f,swap=False,detach=False):
 a,b=e;c,d=f
 if swap:c,d=d,c
 h={c:a,d:b}
 for i in range(N):
  if i not in h:h[i]=n;n+=1
 R=[(h[u],h[v]) for u,v in F]
 if detach:
  # Deliberately keep the shared edge: removing it could destroy the
  # local 4-chromatic certificate. Edge sums are topologically exact.
  raise AssertionError
 return n,norm(list(E)+R)
def wheel(k):
 return k+1,norm([(i,(i+1)%k) for i in range(k)]+[(i,k) for i in range(k)])

def steinberg_edge_tree(count,mode):
 n,E=steinberg()
 N,F=steinberg()
 for j in range(count-1):
  # Each summand has a selectable outer-face edge. Edge-amalgamating
  # planar graphs is planar, iteratively, even if sharing an old edge.
  a=rng.choice(E);b=rng.choice(F)
  n,E=glue_edge(n,E,N,F,a,b,bool(rng.randrange(2)))
  if mode:
   C,D=wheel(rng.choice([5,7,9]))
   n,E=glue_edge(n,E,C,D,rng.choice(E),rng.choice(D),bool(rng.randrange(2)))
   n,E=glue_edge(n,E,4,norm(itertools.combinations(range(4),2)),rng.choice(E),(0,1))
 return n,E

def steinberg_annulus(count,lanes,mode):
 # Disjoint planar disks, each with an arbitrary edge on its external
 # face. Two adjacent ports on that boundary support two noncrossing
 # lane systems: a-terminal ring on one side, b-terminal ring on other.
 # The resulting ladder around an annulus embeds by cyclic disk order.
 # When lanes=1 only a-terminal ring, else both rings.
 n=0;E=[];term=[]
 N,F=steinberg()
 for i in range(count):
  a,b=rng.choice(F)
  term.append((n+a,n+b))
  E.extend((n+u,n+v) for u,v in F);n+=N
 paths=[]
 for i in range(count):
  for l in range(lanes):
   a=term[i][l];b=term[(i+1)%count][l]
   p=[a];k=rng.randrange(1,4)
   if count==2:k=max(2,k) # opposite lanes not same edge
   for _ in range(k-1):p.append(n);n+=1
   p.append(b);E.extend(zip(p,p[1:]));paths.append(p)
 E=norm(E)
 if mode:
  # Attach multiple odd wheels and K4s on selected edges; clean status
  # is recomputed, since some joining edges become triangle edges.
  for p in paths:
   if rng.random()<.4:
    k,F=wheel(rng.choice([5,7]));n,E=glue_edge(n,E,k,F,tuple(sorted(p[:2])),(0,1))
   if rng.random()<.2:
    n,E=glue_edge(n,E,4,norm(itertools.combinations(range(4),2)),tuple(sorted(p[-2:])),(0,1))
 return n,E

def high_girth_cluster_grid(r,c,mode):
 # Square grid of disks with 5/7/9 odd wheels. Edge paths subdivided
 # into at least 3 edges; quotient after contracting each dirty cluster
 # has girth >=12, and all intercluster edges are triangle-free.
 n=0;E=[];ports={};wheel_rims=[]
 for i in range(r):
  for j in range(c):
   k=rng.choice([5,7,9]);N,F=wheel(k)
   E.extend((n+u,n+v) for u,v in F)
   # Four cyclic distinct rim vertices, N,E,S,W.
   T=sorted(rng.sample(range(k),4));ports[i,j]=[n+a for a in T]
   wheel_rims.append(tuple(range(n,n+N)));n+=N
 n0=n;corridors=[]
 for i,j in ports:
  for di,dj,s,t in [(0,1,1,3),(1,0,2,0)]:
   other=(i+di,j+dj)
   if other not in ports:continue
   a=ports[i,j][s];b=ports[other][t]
   k=rng.randint(3,6);P=[a]+list(range(n,n+k-1))+[b];n+=k-1
   E.extend(zip(P,P[1:]));corridors.append(P)
 E=norm(E);A,W=graph_meta(n,E)
 assert all(W[tuple(sorted((u,v)))]==2 for p in corridors for u,v in zip(p,p[1:]))
 # Every wheel is an odd cycle entirely in triangle-edge subgraph.
 assert all(len(w)%2==0 and all(W[tuple(sorted((u,v)))]==4 for u,v in zip(w[:-1],w[1:-1]+w[:1])) for w in wheel_rims)
 if mode:
  # Edge amalgams into wheel clusters (no new triangle on a clean path).
  for w in wheel_rims:
   if rng.random()<.7:n,E=glue_edge(n,E,4,norm(itertools.combinations(range(4),2)),(w[0],w[1]),(0,1))
   if rng.random()<.5:
    N,F=wheel(rng.choice([5,7,9]));n,E=glue_edge(n,E,N,F,(w[1],w[2]),(0,1))
 return n,E

def wheel_k4_grid(r,c,mode):
 n,E,W=wheel_grid(r,c,mode)
 # Interlocking wheel rim vertices inherited from corridor contractions.
 # K4 edge-amalgams added on rim and corridor edges uniformly.
 initial=E
 for _ in range(max(1,r*c//2)):
  n,E=glue_edge(n,E,4,norm(itertools.combinations(range(4),2)),rng.choice(initial),(0,1),bool(rng.randrange(2)))
 return n,E

def main():
 import hashlib,json,sys,time
 sys.setrecursionlimit(30000)
 H=collections.Counter();nodes=0;wits=[];peak=0
 def test(label,n,E,force_unrestricted=False):
  nonlocal nodes,peak
  E=norm(E);H['records']+=1
  A,W=graph_meta(n,E)
  # exact count of odd (triangular) connected dirty-edge clusters:
  adj=[[] for _ in range(n)]
  for (u,v),w in W.items():
   if w==4:adj[u].append(v);adj[v].append(u)
  C=[-1]*n;odd=0
  for i in range(n):
   if C[i]>=0 or not adj[i]:continue
   q=[i];C[i]=0;flag=False
   for u in q:
    for v in adj[u]:
     if C[v]<0:C[v]=C[u]^1;q.append(v)
     elif C[v]==C[u]:flag=True
   odd+=flag
  assert odd>0 and any(w==2 for w in W.values())
  H['nonbipartite dirty clusters']+=odd;H['clean']+=sum(w==2 for w in W.values());H['dirty']+=sum(w==4 for w in W.values())
  x,k=solve(n,E,span=None if force_unrestricted else 3,nodecap=30000);nodes+=k
  if isinstance(x,list):H['full-domain SAT' if force_unrestricted else 'span3 SAT']+=1
  else:
   H['initial '+('capped' if x=='capped' else 'UNSAT')]+=1
   # Never infer unrestricted infeasibility from bounded window.
   x,k=solve(n,E,nodecap=200000);nodes+=k
   H['full-domain '+('SAT' if isinstance(x,list) else 'capped' if x=='capped' else 'UNSAT')]+=1
   if not isinstance(x,list):
    print('HARD',label,n,len(E),x,k,E,flush=True)
    if x is None:raise SystemExit(3)
    return
  assert all(x[u]%3!=x[v]%3 or (abs(x[u]-x[v])==3 and x[u]%6!=x[v]%6) for u,v in E)
  peak=max(peak,check(n,E,x)[2]);wits.append((label,n,E,x))
  if H['records']%10==0:print('PROGRESS',dict(H),'nodes',nodes,flush=True)
 N,F=steinberg();assert (N,len(F))==(166,300) and [cycles_len(N,F,k) for k in (3,4,5)]==[79,0,0]
 for count in [2,3,4,5]:
  for mode in (0,1):
   for j in range(2):test('steinberg-edge '+str((count,mode,j)),*steinberg_edge_tree(count,mode))
 for count in [3,4,5]:
  for lanes in [1,2]:
   for mode in (0,1):test('steinberg-annulus '+str((count,lanes,mode)),*steinberg_annulus(count,lanes,mode))
 for r,c in [(2,3),(3,4),(4,4),(4,5),(5,5),(6,6)]:
  for mode in (0,1):
   for j in range(8):test('girth-cluster-grid '+str((r,c,mode,j)),*high_girth_cluster_grid(r,c,mode),force_unrestricted=(r==2 and j<2))
 for r,c in [(2,2),(2,3),(3,3),(4,4),(5,5)]:
  for mode in (0,1,2):
   for j in range(8):test('wheel-k4-grid '+str((r,c,mode,j)),*wheel_k4_grid(r,c,mode),force_unrestricted=(r==2 and j==0))
 assert len(wits)==H["records"]==244
 print('FINAL',dict(H),'nodes',nodes,'maxspan',peak,'max_n',max(t[1] for t in wits),flush=True)
 print('WITNESS_SHA256',hashlib.sha256(json.dumps(wits,separators=(',',':')).encode()).hexdigest(),flush=True)

def testpins():
 n,E=steinberg();A,W=graph_meta(n,E);N=collections.Counter()
 for (a,b),w in W.items():
  for d in range(1,w+1):
   x,k=solve(n,E,span=4,nodecap=20000,pin=(a,b,d))
   N['tests']+=1
   if isinstance(x,list):N['span4 SAT']+=1
   else:
    x,k=solve(n,E,nodecap=300000,pin=(a,b,d))
    N['unrestricted '+('SAT' if isinstance(x,list) else 'capped' if x=='capped' else 'UNSAT')]+=1
    if not isinstance(x,list):print('hard',(a,b,d),w,x,k,flush=True)
 assert N["span4 SAT"]==N["tests"]==1074
 print('PIN COUNTS',dict(N))
if __name__=='__main__':main();testpins()
print("Round XCI replay PASS")
```
