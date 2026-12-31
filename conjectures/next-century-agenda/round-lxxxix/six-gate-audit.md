Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round LXXXIX • Six gates and executable evidence

**Outcome B: advance to Phase 2 for falsification.** No claim of a proof or of logical independence.

1. **Survival.** Every tested mixed instance has a checked assignment. Searches over selected constructions are not isomorphism-complete. The complete part is the bounded labeled multiplicity census below.
2. **Native semantics.** Distinct edge indices permit parallel edges and loops. The orientation is a reference direction for signed integers. Empty cuts impose no condition, even between components. The law is exactly one circulation, not a pair of modular assignments.
3. **Sharpness.** The five-parallel-edge dipole defeats a prescribed all-one residue lift. The parallel core lifts the constant-two quotient exactly through four bypass paths. On the twelve-port host the minimum core congestion for the hard boundary is one with zeros allowed and three without them. None of these tests forbids choosing a different flow.
4. **Reach.** Both integer and modular Tutte consequences are proved conditionally. Neither is counted as solved. The reverse implication for their conjunction is not proved or disproved.
5. **Interaction.** The exact signed interval criterion and the fixed-residue correction identity expose where the same sign or residue choice must work across cuts. They do not prove that such a choice always exists. The planar bridge assumes signed face incidence; the kernel does not certify graph embeddings.
6. **Priority and reproducibility.** See [firewall](firewall.md) and [transcript](verification.txt). The Python calculations are separate from the Lean theorems. No case relies on interpreting a timeout as unsatisfiability.

## Reproduction

From this directory extract the single Python fence with
`sed -n '/^```python$/,/^```$/{/^```/!p;}' six-gate-audit.md > /tmp/replay.py`
and run `python3 /tmp/replay.py` with assertions enabled. No network or packages.
The successive blocks run in file order, resetting helpers and random generators.
For named snarks, edge arrays and two G52 modular seeds are embedded; see also
[Round LXXXII](../round-lxxxii/six-gate-audit.md) and [Round LXXXIII](../round-lxxxiii/six-gate-audit.md).
The arrays, not their names, specify the tested inputs.

- Census: all labeled loopless graphs with multiplicity 0 through M independently on each unordered vertex pair. The rows (n,M,total,bridge,admissible,mixed) are
  (2,6,7,1,6,0), (3,4,125,24,101,30), (4,3,4096,709,3387,1526), (5,2,59049,13030,46019,27780). Isolates contribute zero divergence. Loops are tested separately. The empty graph occurs once per order.
- The census enumerates cuts up to complementation. Larger fixtures use unit min-cuts between each edge’s endpoints, stopped at four. Loops never cross. Each trial orients edges, supplies unit lower bounds, then solves the residual integral transshipment. A failed orientation is not a failed graph. The fallback searches signed domains by vertex-sum propagation. Every positive answer is checked directly.
- Main stream seed 890017: 207 records, including the two Blanuša dot products, Loupekine, Celmins–Swart, Flower, G52, truncated Petersen, repeated four-pole splices (Kochol-style, not an identification with a named Kochol graph), 2/3-cut joins and the JLPT networks. All 36 ordered zero-sum triples of nonzero signed magnitudes at most four extend at the deleted Petersen vertex, and all four positive magnitudes extend at the specified edge. Glued assignments are rechecked with the **new** capacities.
- Seed 891028 adds four records: rings of six and nine K4 blocks and their Flower attachments. Each ring is 4-regular with at most one independent vertex per block. The all-one modular demand sums to zero but would require 4m/3 sources in m blocks. Then all 1,024 Petersen triangle expansion patterns receive one extra chord between representatives of original clusters 0 and 2. The chord is the unique protected edge in every such test.
- Planar streams each start at 89091. Heights are checked against every difference. Span ≤4 is only a sufficient search window. Simple inputs have cap four on triangles and two elsewhere. Adding parallel copies can only relax this test. For the 1,312 records, Hajós non-3-colorability follows inductively from K4: both deleted edges would have identically colored ends, contradicting the new edge. Other ordinary color tests use the 3-core and exact search. The Steinberg graph is built separately from Figures 1–3 of [Cohen-Addad et al.](https://arxiv.org/abs/1604.05108); local contact enumeration and the two gluing steps explain why the span-three witness is not a proper three-coloring.
- Additional probes: 64 subdivided bipartite grids, 336 vertex-disjoint triangles inserted across faces of perimeter 12, 16, 20 or 24 with disjoint original neighborhoods; 2,699 span-three records; and 3,162 selected facial triangles, testing all 24 injective preassignments from 0..3 on each. These are counts of generated records, not distinct isomorphism classes.

```python
# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Round LXXXIX exact integer-flow tests. Standard library only."""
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

def brute_caps(E,n):
    # exact independent cut enumerator for small census
    dangerous=set()
    for S in range(1,1<<(n-1)):
        cross=[i for i,(u,v) in enumerate(E) if ((S>>u)^(S>>v))&1]
        if len(cross)==1:return None
        if len(cross)<=3:dangerous.update(cross)
    return [4 if i in dangerous else 2 for i in range(len(E))]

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

def solve(E,C,tries=100):
    if not E:return [],0,0
    for i in range(tries):
        f=orientation_flow(E,C,balanced_orientation(E))
        if f is not None:return f,i+1,0
    f,nodes=exact(E,C);return f,tries,nodes

def census():
    for n,mult in [(2,6),(3,4),(4,3),(5,2)]:
        counts=Counter();tries=nodes=0;P=list(combinations(range(n),2))
        for aa in product(range(mult+1),repeat=len(P)):
            E=tuple(e for e,m in zip(P,aa) for _ in range(m));C=brute_caps(E,n)
            if C is None:counts['bridge']+=1;continue
            counts['tested']+=1
            if 2 in C and 4 in C:counts['mixed']+=1
            elif 2 in C:counts['all2']+=1
            elif 4 in C:counts['all4']+=1
            else:counts['empty']+=1
            # Check actual finite flow through all isolated vertices; maxflow labels can omit trailing isolated vertices.
            f,t,k=solve(E,C,tries=20);tries+=t;nodes+=k
            if f is None:raise AssertionError(('COUNTEREXAMPLE',E,C,k))
            if f=='capped':raise AssertionError(('UNDECIDED',E,C,k))
        print('census',n,mult,dict(sorted(counts.items())),'orientation trials',tries,'exact nodes',nodes,flush=True)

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
def expand(E,S):
    V=range(vertices(E));I={};W=[];F=[];ports={}
    for v in V:
        I[v]=len(W);W.extend([v]*(3 if v in S else 1))
        if v in S:
            F.extend(combinations(range(I[v],I[v]+3),2))
            for j,i in enumerate(k for k,e in enumerate(E) if v in e):ports[v,i]=I[v]+j
    return norm(F+[(ports.get((u,i),I[u]),ports.get((v,i),I[v])) for i,(u,v) in enumerate(E)])
def disjoint(E,F):
    n=vertices(E);return list(E)+[(u+n,v+n) for u,v in F]
def sum2(E,F,e=0,h=0):
    n=vertices(E);u,v=E[e];a,b=F[h]
    return norm([x for i,x in enumerate(E) if i!=e]+[(x+n,y+n) for i,(x,y) in enumerate(F) if i!=h]+[(u,a+n),(v,b+n)])
def sum3(E,F,u=0,v=0,perm=(0,1,2)):
    P=[b if a==u else a for a,b in E if u in (a,b)];Q=[b if a==v else a for a,b in F if v in (a,b)]
    assert len(P)==len(Q)==3
    n=vertices(E);L=[e for e in E if u not in e]+[(a+n,b+n) for a,b in F if v not in (a,b)]+[(a,Q[j]+n) for a,j in zip(P,perm)]
    R={a:i for i,a in enumerate(sorted(set(sum(([a,b] for a,b in L),[]))))}
    return norm((R[a],R[b]) for a,b in L)
def attach2(E,F,a,b,u,v):
    n=vertices(E);return norm(disjoint(E,F)+[(a,u+n),(b,v+n)])
def attach3(E,F,P,Q):
    n=vertices(E);return norm(disjoint(E,F)+[(a,b+n) for a,b in zip(P,Q)])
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
def chord_augmented(E,C):
    P=norm(NAMED['G52a']);old=set(P)
    assert len(E)==len(P)+1
    a,b=next(e for e in E if e not in old)
    for t in (1,2,3,4):
        base=lift_mod5(P,[4]*len(P),[(t*x)%5 for x in MOD5['G52a']])
        for val in (1,-1,2,-2):
            # use a residual path b->a (if val signed negative, increments reverse).
            S=[[] for _ in range(vertices(E))]
            for e,x in zip(P,base):
                u,v=e
                if 0<abs(x+val)<=4:S[u].append((v,e,val))
                if 0<abs(x-val)<=4:S[v].append((u,e,-val))
            prev={b:None};Q=deque([b])
            while Q and a not in prev:
                u=Q.popleft()
                for v,e,d in S[u]:
                    if v not in prev:prev[v]=(u,e,d);Q.append(v)
            if a not in prev:continue
            f=dict(zip(P,base));f[a,b]=val;v=a
            while v!=b:
                u,e,d=prev[v];f[e]+=d;v=u
            z=[f[e] for e in E]
            if all(0<abs(x)<=c for x,c in zip(z,C)):verify(E,C,z);return z
    return None
def test(name,E,tries=200,known=None):
    global records
    E=norm(E);C=capacities(E)
    assert C is not None,(name,'bridge')
    if vertices(E)<=10:assert C==brute_caps(E,vertices(E))
    if known is not None:f,t,k=known,0,0
    elif name=='G52-chord1' and (zz:=chord_augmented(E,C)) is not None:f,t,k=zz,0,0
    elif name in MOD5 and all(c==4 for c in C):f,t,k=lift_mod5(E,C,MOD5[name]),0,0
    else:f,t,k=solve(E,C,tries)
    if f is None:
        print('COUNTEREXAMPLE',name,E,C,k,flush=True);raise AssertionError(name)
    if f=='capped':
        print('UNDECIDED',name,'n',vertices(E),'m',len(E),'nodes',k,flush=True)
        raise AssertionError(('search capped',name))
    verify(E,C,f);records['verified']+=1
    if 2 in C and 4 in C:records['mixed']+=1
    if all(c==2 for c in C):records['all2']+=1
    if all(c==4 for c in C):records['all4']+=1
    print('target',name,'n',vertices(E),'m',len(E),'safe',C.count(2),'dangerous',C.count(4),'trial',t,'exact nodes',k,'flow',tuple(f),flush=True)
    return f
def oddjoin(E,v,F,w,arity):
    # Remove v in E and w in F, then join selected ports; add parallel internal
    # edges in each graph as needed to lift a cubic port to higher degree by copying.
    P=[b if a==v else a for a,b in E if v in (a,b)]
    Q=[b if a==w else a for a,b in F if w in (a,b)]
    assert len(P)==len(Q)==arity
    n=vertices(E)
    L=[e for e in E if v not in e]+[(a+n,b+n) for a,b in F if w not in (a,b)]+[(a,b+n) for a,b in zip(P,Q)]
    R={a:i for i,a in enumerate(sorted(set(sum(([a,b] for a,b in L),[]))))}
    return norm((R[a],R[b]) for a,b in L)
def insertion(E,i,F,j=0):
    # 2-cut insertion of P10-e or other graph minus an edge (two-port).
    return sum2(E,F,i,j)
def four_insert(E,F,i,j,a,b,sw=False):
    # Four-port splice cut two independent edges in each graph, connect four ends.
    P=[x for k in (i,j) for x in E[k]];Q=[x for k in (a,b) for x in F[k]]
    assert len(set(P))==len(set(Q))==4
    if sw:Q=[Q[0],Q[2],Q[1],Q[3]]
    n=vertices(E)
    return norm([e for k,e in enumerate(E) if k not in (i,j)]+[(u+n,v+n) for k,(u,v) in enumerate(F) if k not in (a,b)]+[(u,v+n) for u,v in zip(P,Q)])
def ind_edges(E):
    return next((i,j) for i,j in combinations(range(len(E)),2) if len(set(E[i]+E[j]))==4)
def hard():
    global records
    records=Counter()
    P=petersen();B=norm(NAMED['dot2']);B2=norm(NAMED['dot3']);L=norm(NAMED['Loupekine1']);G=G12()
    # G12 is exact 4regular, 4-edge-connected, alpha=3 (one per K4).
    assert all(sum(v in e for e in G)==4 for v in range(12))
    assert capacities(G)==[2]*24
    assert not any(all(norm([e])[0] not in G for e in combinations(S,2)) for S in combinations(range(12),4))
    assert any(all(norm([e])[0] not in G for e in combinations(S,2)) for S in combinations(range(12),3))
    # b=1 mod3 orientation demands force 4 outdegree4 vertices, impossible.
    print('G12 4regular 4ec alpha3 nonZ3-connected boundary b=1 verified',flush=True)
    for n,E in NAMED.items():test(n,E)
    for n in (5,7,9,11):test('FlowerJ'+str(n),flower(n))
    for S in ({0},{0,1,2},{1,3,4,5,6,7},{0,1,2,3,5,8,9},set(range(10))):
        test('P10-truncate-'+''.join(map(str,sorted(S))),expand(P,S))
    test('G12',G)
    # More 4ec cores: odd degrees, even degrees, doubled cycles.
    for n in (5,6,7,8,10):
        test('K'+str(n),K(n))
        E=norm([(i,(i+1)%n) for i in range(n)]*2)
        test('doubleCycle'+str(n),E)
        if n%2==0:test('doubledCycle+antipodal'+str(n),norm(E+tuple((i,i+n//2) for i in range(n//2))))
    # chord and parallel augmentations of cubic graphs, all n between 10 and 52
    for name,E in [('P10',P),('B1',B),('B2',B2),('J5',flower(5)),('L1',L),('G52',norm(NAMED['G52a']))]:
        n=vertices(E);non=[e for e in combinations(range(n),2) if e not in E]
        for extra in (1,2,4,8):
            for kind,cand in [('chord',non),('parallel',E)]:
                EE=norm(list(E)+rng.sample(list(cand),extra))
                test(name+'-'+kind+str(extra),EE)
        # 4-edge-connected complete core attached by 2/3 cuts
        for base,core in [('K5',K(5)),('G12',G)]:
            test(name+'-2sum-'+base,sum2(E,core,0,0))
            test(name+'-3attach-'+base,attach3(E,core,(0,1,2),(0,1,2)))
            test(name+'-4insert-'+base,four_insert(E,core,*ind_edges(E),*ind_edges(core)))
    # 3-cut P10-v attachment to a core: replace any core vertex of degree3 by P10-v;
    # retaining degree>=4 core, attach ports to three distinct core vertices instead.
    for core_name,core in [('G12',G),('K5',K(5)),('K6',K(6)),('G12x2',attach2(G,G,0,1,0,1))]:
        for rep in range(3):
            for m in (2,3):
                if m==2:
                    u,v=rng.sample(range(vertices(core)),2)
                    E=attach2(core,P,u,v,0,1)
                    test(core_name+'+P10-two-direct-'+str(rep),E)
                else:
                    # P10-v 3-pole external links, old vertex removed
                    v=rep;ports=[b if a==v else a for a,b in P if v in (a,b)]
                    mapping={a:i for i,a in enumerate(x for x in range(10) if x!=v)}
                    F=norm((mapping[a],mapping[b]) for a,b in P if v not in (a,b))
                    E=attach3(core,F,rng.sample(range(vertices(core)),3),[mapping[x] for x in ports])
                    test(core_name+'+P10-v-'+str(rep),E)
        # repeated P10-e inserted on distinct edges
        E=core
        prior,_,_=solve(E,capacities(E));assert prior not in (None,'capped')
        for j in range(4):
            # Exact two-cut lift through Petersen-e: current on removed edge is preserved.
            n=vertices(E);u,v=E[j];a,b=P[j];x=prior[j]
            g,k=exact(P,[4]*len(P),fixed={j:-x});assert g not in (None,'capped')
            combined=[(e,f) for i,(e,f) in enumerate(zip(E,prior)) if i!=j]
            combined += [((s+n,t+n),f) for i,((s,t),f) in enumerate(zip(P,g)) if i!=j]
            combined += [((u,a+n),x),((v,b+n),-x)]
            combined.sort(key=lambda z:z[0])
            E=insertion(E,j,P,j);assert [e for e,f in combined]==list(E)
            prior=test(core_name+'+P10-e-many-'+str(j+1),E,known=[f for e,f in combined])
    for base in (P,B,flower(5)):
        for F in (P,B,L):
            test('3sum-'+str(vertices(base))+'-'+str(vertices(F)),sum3(base,F))
            test('2sum-'+str(vertices(base))+'-'+str(vertices(F)),sum2(base,F))
            test('4splice-'+str(vertices(base))+'-'+str(vertices(F)),four_insert(base,F,*ind_edges(base),*ind_edges(F),True))
    # Kochol-style repeated 4-pole insertion; not claimed to be a specific named snark.
    E=P
    for i in range(1,5):
        E=four_insert(E,P,*ind_edges(E),*ind_edges(P),bool(i%2))
        test('Kochol-style-4pole-chain-'+str(i),E)
    # Cross linked K4 blocks: each port gets one extra edge; degree4 everywhere.
    for m in (4,5,8):
        E=[(a+4*i,b+4*i) for i in range(m) for a,b in K(4)]
        E += [(4*i+2+j,4*((i+1)%m)+j) for i in range(m) for j in range(2)]
        E=norm(E);test('K4-ring-'+str(m),E)
        F=E
        for j in range(3):
            F=attach2(F,P,j,j+1,0,1)
            test('K4-ring+P10-'+str(m)+'-'+str(j+1),F)
    # loops and disconnected mixed cases, exact flow verifier ignores loops in cuts.
    test('disjoint-G12-P10-loops',norm(disjoint(G,P)+[(0,0),(12,12),(15,15)]))
    # Complete exact boundary signature screen at Petersen vertex and edge.
    # All three edges at v=0 point outward since canonical orientation is lower->higher.
    port=[i for i,e in enumerate(P) if 0 in e];assert len(port)==3
    valid=[];bad=[]
    for a,b in product((-4,-3,-2,-1,1,2,3,4),repeat=2):
        c=-a-b
        if not 0<abs(c)<=4:continue
        f,k=exact(P,[4]*15,fixed=dict(zip(port,(a,b,c))))
        assert f!='capped'
        (valid if f is not None else bad).append((a,b,c))
    assert len(valid)==36 and not bad
    print('P10-v exact all boundary triples feasible',len(valid),'infeasible',len(bad),bad,flush=True)
    e=0
    feasible=[]
    for x in (1,2,3,4):
        f,k=exact(P,[4]*15,fixed={e:x})
        assert f!='capped'
        if f is not None:feasible.append(x)
    assert feasible==[1,2,3,4]
    print('P10-e boundary magnitudes',feasible,flush=True)
    # Multi-copy severe 3-pole attachments distributed across all G12 vertices.
    for copies in (2,4,6,8):
        EE=G
        v=0;ports=[b if a==v else a for a,b in P if v in (a,b)]
        mapping={a:i for i,a in enumerate(x for x in range(10) if x!=v)}
        F=norm((mapping[a],mapping[b]) for a,b in P if v not in (a,b))
        for j in range(copies):
            R=[(3*j+i)%12 for i in range(3)]
            EE=attach3(EE,F,R,[mapping[x] for x in ports])
        # Contract each 3-pole to a degree-three vertex; preserve all actual cap restrictions.
        small=norm(list(G)+[( (3*j+i)%12,12+j) for j in range(copies) for i in range(3)])
        EC=capacities(EE);CC=dict(zip(EE,EC));smallC=[CC[e] if e in G else 4 for e in small]
        q,_,_=solve(small,smallC);assert q not in (None,'capped')
        coreflow=dict(zip(small,q));combined=[(e,coreflow[e]) for e in G]
        for j in range(copies):
            offset=12+9*j
            R=[(3*j+i)%12 for i in range(3)]
            b=[coreflow[(a,12+j)] for a in R]
            g,k=exact(P,[4]*15,fixed=dict(zip(port,b)));assert g not in (None,'capped')
            combined += [((mapping[a]+offset,mapping[t]+offset),x) for (a,t),x in zip(P,g) if 0 not in (a,t)]
            combined += [((a,mapping[t]+offset),x) for a,t,x in zip(R,ports,b)]
        combined.sort(key=lambda z:z[0]);assert [e for e,f in combined]==list(EE)
        test('G12+P10-v-multicopy-'+str(copies),EE,known=[f for e,f in combined])
    print('target summary',dict(sorted(records.items())),flush=True)
    print('PASS',flush=True)
if __name__=='__main__':census();hard()
# Independent perturbations, with a separate random stream
rng=Random(891028)
for m in (6,9):
    R=norm([(a+4*i,b+4*i) for i in range(m) for a,b in K(4)]+
           [(4*i+2+j,4*((i+1)%m)+j) for i in range(m) for j in range(2)])
    assert capacities(R)==[2]*(8*m) and 4*m%3==0 and (4*m)//3>m
    test('zero-sum K4-ring-'+str(m),R)
    test('zero-sum K4-ring+Flower-'+str(m),attach3(R,flower(5),(0,4,8),(1,5,9)))
def all_subsets():
    digest=hashlib.sha256();P=petersen()
    for mask in range(1024):
        X=expand(P,{i for i in range(10) if mask>>i&1})
        # One new chord spanning two nonadjacent original vertex clusters 0,2.
        e=(0,2+2*(mask&3).bit_count())
        assert e not in X
        E=norm(X+(e,));C=capacities(E)
        assert C[E.index(e)]==2 and C.count(2)==1
        f,t,k=solve(E,C,tries=30)
        assert f not in (None,'capped'),mask
        verify(E,C,f)
        digest.update(repr((mask,E,C,f)).encode())
    print('All 1024 triangle patterns + chord witnesses',digest.hexdigest())
all_subsets()

# Round LXXXIX exact planar tension probe; Python stdlib only.
import random,itertools,heapq,collections
rng=random.Random(89091)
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
def solve(n,E,span=None,nodecap=1000000):
 # Exact integer-domain CSP. For unrestricted case, global translation
 # places one root per connected component at zero, with finite allowed
 # ranges from weighted shortest paths. Reflection fixes one neighbor sign.
 A,W=graph_meta(n,E);AD=[[] for _ in range(n)]
 for (u,v),w in W.items():AD[u].append((v,w));AD[v].append((u,w))
 if span is not None:
  # Fix only one arbitrary root? For bounded [0,span], translation to
  # root zero can lose solutions. Keep all labels; global reflection
  # root value <= floor(span/2) without loss.
  off=0;B=span;nD=[(1<<(span+1))-1]*n
  if n:nD[0]&=(1<<(span//2+1))-1
 else:
  off=4*(n-1);B=2*off;nD=[0]*n;seen=set()
  for r in range(n):
   if r in seen:continue
   D={r:0};Q=[(0,r)]
   while Q:
    d,u=heapq.heappop(Q)
    if D[u]!=d:continue
    for v,w in AD[u]:
     t=d+w
     if t<D.get(v,10**12):D[v]=t;heapq.heappush(Q,(t,v))
   seen.update(D)
   for u,d in D.items():nD[u]=((1<<(2*d+1))-1)<<(off-d)
   if AD[r]:
    v,w=AD[r][0];nD[v]&=((1<<w)-1)<<(off+1)
 full=(1<<(B+1))-1
 # AC-3 edge relation via dilation (exclude zero difference).
 def support(D,w):
  R=0
  for d in range(1,w+1):R|=(D<<d)|(D>>d)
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
 if isinstance(x,list):check(n,E,x)
 return x,nodes

def color3(n,E):
 # Reduce to the 3-core. Vertices removed at degree <= 2 can always
 # be colored in reverse order. Order the solver by the core vertices.
 A,_=graph_meta(n,E)
 alive=set(range(n))
 while True:
  v=next((v for v in sorted(alive) if len(A[v]&alive)<3),None)
  if v is None:break
  alive.remove(v)
 if not alive:return True
 idx={x:i for i,x in enumerate(sorted(alive))}
 return solve(len(idx),norm((idx[u],idx[v]) for u,v in E if u in idx and v in idx),span=2,nodecap=5000)[0]
def emb_triang(n,flips):
 # Explicit spherical faces: insert vertex into a triangular face or flip
 # a diagonal between its two incident faces. Planarity follows at each step.
 F=[(0,1,2),(0,1,3),(0,2,3),(1,2,3)];N=4
 while N<n:
  i=rng.randrange(len(F));a,b,c=F.pop(i)
  F +=[(N,a,b),(N,a,c),(N,b,c)];N+=1
 for _ in range(flips*n):
  I=collections.defaultdict(list)
  for j,f in enumerate(F):
   for e in itertools.combinations(sorted(f),2):I[e].append(j)
  e=rng.choice(list(I));a,b=I[e]
  c=next(v for v in F[a] if v not in e);d=next(v for v in F[b] if v not in e)
  if c==d or tuple(sorted((c,d))) in I:continue
  F[a]=(c,d,e[0]);F[b]=(c,d,e[1])
 E=norm(e for f in F for e in itertools.combinations(f,2))
 assert len(E)==3*n-6 and len(F)==2*n-4
 return E,F

def connected(n,E):
 A,_=graph_meta(n,E);q=[0];S={0}
 for u in q:
  for v in A[u]:
   if v not in S:S.add(v);q.append(v)
 return len(S)==n

def hajos(nj):
 # Planar Hajós sum: remove one edge of each graph, identify their first
 # endpoints, and connect the second endpoints. Put chosen edges on outer
 # faces before identification; the bridge is drawn through exterior void.
 E=list(itertools.combinations(range(4),2));n=4
 for _ in range(nj):
  a,b=rng.choice(E);E.remove((a,b));v=[a,n,n+1,n+2];n+=3
  E += [tuple(sorted((v[i],v[j]))) for i,j in itertools.combinations(range(4),2) if (i,j)!=(0,1)]
  E.append(tuple(sorted((b,v[1]))));E=list(norm(E))
 return n,norm(E)

def grid(r,c,faces):
 # Square grid embedded in plane, independent selected face triangles
 # by adding one interior vertex connected to 3 of 4 corners.
 V=lambda i,j:i*c+j
 E=[(V(i,j),V(i+1,j)) for i in range(r-1) for j in range(c)]+[(V(i,j),V(i,j+1)) for i in range(r) for j in range(c-1)]
 n=r*c
 for i,j in faces:
  corners=[V(i,j),V(i+1,j),V(i+1,j+1),V(i,j+1)]
  # Add inside each chosen face without crossing.
  for a in rng.sample(corners,3):E.append((n,a))
  n+=1
 return n,norm(E)
def grid_disjoint(k):
 # At least twelve pairwise vertex-disjoint face neighborhoods.
 r=2*k+2;c=8
 return grid(r,c,[(2*i,2*j) for i in range(k) for j in range(4)])

def prism(n):
 E=[(i,(i+1)%n) for i in range(n)]+[(n+i,n+(i+1)%n) for i in range(n)]+[(i,n+i) for i in range(n)]
 return 2*n,norm(E)

def main():
 H=collections.Counter();witnesses=[];maxspan=0;hard=[];nodes=0;fourchrom=0
 def test(name,n,E):
  nonlocal nodes,maxspan,fourchrom
  E=norm(E);H['records']+=1
  # Hajós join: a three-coloring forces equality on each deleted edge,
  # contradicting the new edge, inductively from K4.
  c3=None if name.startswith("Hajos ") else color3(n,E)
  if c3 is None:fourchrom+=1;H['3color_UNSAT']+=1
  elif c3=="capped":raise AssertionError(name)
  else:H['3color SAT']+=1
  x,k=solve(n,E,span=4,nodecap=100000);nodes+=k
  if isinstance(x,list):
   q=check(n,E,x);maxspan=max(maxspan,q[2]);H['span4 SAT']+=1
  else:
   H['span4 '+('capped' if x=='capped' else 'UNSAT')]+=1
   x,k=solve(n,E,nodecap=2000000);nodes+=k
   if isinstance(x,list):
    H['unrestricted SAT']+=1
    q=check(n,E,x);maxspan=max(maxspan,q[2]);hard.append((name,n,E,x))
    print('BIGGER SPAN',name,n,q,'witness',x,flush=True)
   else:
    H['unrestricted '+('capped' if x=='capped' else 'UNSAT')]+=1
    print('HARD',name,n,len(E),x,k,'edges',E,flush=True)
    if x is None:raise SystemExit(3)
  assert isinstance(x,list)
  witnesses.append((name,n,E,x))
  if H['records']%100==0: print('PROGRESS',dict(H),'nodes',nodes,flush=True)
 for n in [4,6,8,10,12,16,24,32,48,64]:
  for i in range(20):
   E,F=emb_triang(n,5)
   test('triangulation',n,E)
   for p in [.08,.16,.25,.35,.45,.55]:
    R=norm(e for e in E if rng.random()>p)
    if connected(n,R):test('triangulation deletion '+str(p),n,R)
 for j in [1,2,3,4,5,8,12]:
  for i in range(20):
   n,E=hajos(j);test('Hajos '+str(j),n,E)
 for k in [3,4,5,6,8]:
  for i in range(5):
   n,E=grid_disjoint(k);test('disjoint triangles grid '+str(4*k),n,E)
 for r,c in [(4,4),(5,6),(8,8),(10,12),(16,16)]:
  for i in range(10):
   F=[(a,b) for a in range(r-1) for b in range(c-1) if rng.random()<.4]
   n,E=grid(r,c,F);test('grid inserted triangles',n,E)
 for j in range(3,18):
  n,E=prism(j);test('prism',n,E)
 print('FINAL',dict(H),'nodes',nodes,'maxspan',maxspan,'4chromatic',fourchrom,flush=True)
 # Stable digest of all actual constructive witness vectors/edge lists.
 import hashlib,json
 print('WITNESS_SHA256',hashlib.sha256(json.dumps(witnesses,separators=(',',':')).encode()).hexdigest(),flush=True)
 print('BIGGER_WITNESSES',hard,flush=True)

# Cohen-Addad et al. (arXiv:1604.05108v2), actual Figures 1--3.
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


def steinberg_test():
 n,E=steinberg()
 assert n==166 and len(E)==300
 C=[cycles_len(n,E,k) for k in (3,4,5)]
 assert C==[79,0,0]
 # Lemmas 1-2 and Thm 3 of source, with G1 equal-contact obstruction
 # independently checked above, prove 3-color UNSAT of the assembled graph:
 # in G2 equal outer contacts force d,e,f avoid their common color despite
 # forming a triangle. In G, b,c,c' triangle and a-b edge force c or c'
 # same as a, so corresponding d,e,f triangle avoids that color.
 x,k=solve(n,E,span=4,nodecap=500000)
 assert isinstance(x,list) and check(n,E,x)==(63,237,3)
 print('STEINBERG',n,len(E),'cycles345',C,'DFS nodes',k,'clean,dirty,span',check(n,E,x),flush=True)
 print('STEINBERG WITNESS',x,flush=True)

if __name__=='__main__':
 main()
 steinberg_test()

def long_faces():
    count=tri=0
    for step in (3,4,5,6):
        for r,c in ((2,2),(3,4),(5,6),(7,8)):
            for shift in range(4):
                # Embedded rectangular grid, each side subdivided into step edges.
                n=r*c
                E=[]
                for v in range(n):
                    for w in ([v+1] if v%c+1<c else [])+([v+c] if v+c<r*c else []):
                        path=[v]+list(range(n,n+step-1))+[w]
                        n+=step-1
                        E.extend(zip(path,path[1:]))
                A,W=graph_meta(n,norm(E))
                assert all(w==2 for w in W.values())
                T=[]
                for i in range(0,r-1,2):
                    for j in range(0,c-1,2):
                        a=i*c+j
                        vs=[a,a+1,a+c+1,a+c]
                        vs.pop((shift+i+j)%4)
                        assert all(not A[x]&A[y] for x,y in itertools.combinations(vs,2))
                        T.extend(itertools.combinations(vs,2))
                E=norm(E+T)
                x,_=solve(n,E,span=4,nodecap=100000)
                assert isinstance(x,list) and check(n,E,x)[1]==len(T)
                count+=1;tri+=len(T)//3
    print('long face tests',count,'disjoint triangles inserted',tri)
long_faces()
rng=random.Random(89091)
def main():
 H=collections.Counter();hard=[]
 def test(name,n,E):
  E=norm(E);H['records']+=1
  x,k=solve(n,E,span=3,nodecap=500000)
  if x is None:
   y,ky=solve(n,E,span=4,nodecap=500000)
   assert isinstance(y,list)
   hard.append((n,len(E),name,E,y,k));H['span3 UNSAT']+=1
   if len(hard)<=5: print('SPAN3 UNSAT',n,len(E),name,E,'span4 witness',y,'DFS',k,flush=True)
  elif isinstance(x,list): H['span3 SAT']+=1
  else:H['span3 capped']+=1
 for n in [4,6,8,10,12,16,24,32,48,64]:
  for i in range(30):
   E,F=emb_triang(n,6)
   test('triangulation',n,E)
   for p in [.04,.08,.12,.16,.2,.25,.35,.45,.55]:
    R=norm(e for e in E if rng.random()>p)
    if connected(n,R):test('tri deletion '+str(p),n,R)
 for j in [1,2,3,4,5,8,12]:
  for i in range(30):
   n,E=hajos(j);test('Hajos '+str(j),n,E)
 print('SHARP FINAL',dict(H),flush=True)
 assert H["records"]==H["span3 SAT"]==2699
main()
rng=random.Random(89091)
# Exact span3 solver with external fixed colors on a triangle, no
# reflection normalization (would constrain precoloring).
def pinned(n,E,fix,span=3):
 A,W=graph_meta(n,E);AD=[[] for _ in range(n)]
 for (u,v),w in W.items():AD[u].append((v,w));AD[v].append((u,w))
 full=(1<<(span+1))-1;D=[full]*n
 for u,c in fix.items():D[u]=1<<c
 nodes=0
 def support(D,w):
  R=0
  for d in range(1,w+1):R|=(D<<d)|(D>>d)
  return R&full
 def dfs(D,Q):
  nonlocal nodes
  nodes+=1;Q=list(Q)
  while Q:
   u=Q.pop()
   for v,w in AD[u]:
    z=D[v]&support(D[u],w)
    if z==D[v]:continue
    if not z:return None
    D[v]=z;Q.append(v)
  if all(x.bit_count()==1 for x in D):return [x.bit_length()-1 for x in D]
  u=min((i for i,x in enumerate(D) if x.bit_count()>1),key=lambda i:(D[i].bit_count(),-len(AD[i]),i))
  for c in range(span+1):
   b=1<<c
   if D[u]&b:
    DD=D.copy();DD[u]=b;z=dfs(DD,[u])
    if z is not None:return z
  return None
 x=dfs(D,range(n))
 if x is not None:check(n,E,x)
 return x,nodes
def main():
 H=collections.Counter();U=[]
 for n in [8,12,16,24,32,48,64]:
  for _ in range(500):
   E,F=emb_triang(n,8);abc=rng.choice(F);keep=set(norm(itertools.combinations(abc,2)))
   R=norm(e for e in E if e in keep or rng.random()>.24)
   if not connected(n,R):continue
   H['graphs']+=1
   patterns=list(itertools.permutations(range(4),3))
   failed=[x for x in patterns if pinned(n,R,dict(zip(abc,x)))[0] is None]
   if failed:
    H['restricted']+=1
    U.append((n,R,abc,failed))
    print('GADGET',n,len(R),'boundary',abc,'failed',failed,flush=True)
    if len(U)>=20:break
  if len(U)>=20:break
 print('FINAL',dict(H),flush=True)
 assert not U and H["graphs"]==3162
main()
print("Round LXXXIX replay PASS")
```
