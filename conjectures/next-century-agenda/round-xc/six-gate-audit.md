Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XC · six-gate review and exact reproduction

**Outcome B — provisional advance to Phase 3.** The source predicate is unchanged. This is not a solution or promotion.

1. **Counterexamples.** All 288 empty intersections in the rewiring experiment had a verified one-edge cut. Every bridgeless wiring had a nonempty intersection. All tested mixed snark hybrids and all planar tension inputs returned explicit feasible assignments.
2. **Carrier.** [The new Lean file](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseTwo.lean) imports the frozen carrier and constants. No conversion to simple graphs. Signed currents use reference directions; ports are not independently sign-quotiented. A loop counts twice for parity.
3. **Sharpness.** The kernel proves failure at (2,4,2), (3,3,2), (3,4,1), and throughout the strict lower orthant inside (3,4,2). Positive witnesses at the original point hold on all three obstructing graphs. Necessity does not prove sufficiency.
4. **Reach.** Phase 1's conditional projections still apply. Phase 2 reduces the unchanged law to testing nonempty cuts of size at least three. This is not the ordinary 3-flow conjecture at connectivity three. In particular cubic inputs with 3-cuts still matter.
5. **Interaction.** Complete signed relations, not merely compatible separate marginals, are necessary and sufficient. Loss of a particular contracted flow, failure of a chosen residue lift, and arbitrarily large pinned span do not imply graph-wide failure. No claim of independence from the conjunction.
6. **Priority and audit.** [Source review](firewall.md), [local verification](verification.txt). The replay is separate evidence and is not imported by Lean.

## How the finite checks work

**Signed interfaces.** For each of 25 base records form the assembled multigraph first. Check endpoint min-cuts by integral augmenting paths stopped at four. At a vertex, form the exact relation of nonzero signed incident assignments with zero net sum. Join factors on common occurrence indices; eliminate an internal variable only after combining all its remaining constraints. A K4 ring can instead tabulate the divergences of all 4⁶ internal assignments and compose a 16-state relation on successive pairs of currents. A closed walk must return to its starting state. The wrap uses cyclic signs; the corresponding reference-direction change is bijective. Tested four-port three-block ring controls cross-check elimination against transfer. Every domain is finite. No search-depth threshold is used for these complete relations.

All ports point from core to outside. The sets A and B are compatible when their signed **port vectors agree**, because they enter the two balance equations with opposite signs. Their induced internal demands therefore cancel. Separate counts for aggregated demands handle repeated socket vertices. In a representative six-port puncture, 510 possibilities on each three-port group give 15,198 combinations after enforcing total zero, but only 9,090 extend together. The lost 6,108 are spurious combinations, not counterexamples.

For each of the 19 mixed six-port records, run all 720 assignments of the outside half-edges. Recompute the cut classes structurally for each wiring. Each core component is internally 4-edge-connected by a root-to-every-vertex check. Every remaining edge still has a degree-three outside endpoint. Thus each cut of size below four leaves every core component intact, and min-cut on the collapsed network detects all bridges and two-cuts. Reordering the outside tuple by the inverse permutation computes the exact intersection; occasionally it is cheaper to count hits in the complement inside the balanced six-tuple universe. The script checks emptiness against bridge presence independently. These are labeled assignments including repeats, not nonisomorphic graphs. The six K5 controls are not in this factorial sweep.

**Planar.** Disk wheels are joined in side order, with disjoint corridor contractions; splitting grid edges and coning selected odd faces gives the shared-rim family. Recompute triangles after assembly. An odd rim excludes a three-coloring because the hub consumes one color. Heights in 0..3 that pass every edge inequality prove unrestricted existence; the search never concludes unrestricted failure from a bounded-window failure. The unrestricted fallback can translate a root in each component to zero, use the weighted distance from it as the absolute bound and reflect once. No fallback failure or capped case is counted. For drift chains the script uses m pairs whereas the Lean strip uses m+1 pairs. The kernel proves a lower bound on every pinned realization via the endpoint difference, and attains the bound on the strip. Extra wheel and path labels on decorated instances are checked in Python.

**Hybrids.** See [Phase 1 fixtures and solver](../round-lxxxix/six-gate-audit.md). Recompute assembled cut classes even when starting with a known flow seed. After restricting to protected edges, repeatedly remove edges separated by cuts smaller than four in the remaining graph. A removed edge cannot belong to any 4-edge-connected subgraph, by induction and restriction of its separating cut. Conversely each final nontrivial component has no smaller cut. Validate each flow by summing at every vertex and testing each signed value directly. Construction counts are not a census. Random streams are reset in the corresponding blocks (planar 90091, hybrids 900317); the boundary sweep is deterministic.

## Replay

Use CPython 3 with assertions enabled. From this directory:

    sed -n '/^```python$/,/^```$/{/^```/!p;}' six-gate-audit.md > /tmp/replay.py
    python3 /tmp/replay.py

One standalone script, standard library only. Each block runs before the next block installs its own helpers. The WIRE and CONNECTIVITY rows report histograms (intersection size, frequency) and ((minimum nonempty cut, intersection size), frequency), respectively.

```python
# Author: Zijian Zeng
# Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
# ORCID: 0000-0002-6038-5155
# Email: ShawnZengAI@outlook.com
"""Exact signed boundary-relation intersections for CutLocalizedFiveFlow."""
from itertools import product,combinations
from collections import defaultdict,Counter,deque
from functools import lru_cache
import hashlib
def norm(E):return tuple(sorted(tuple(sorted(e)) for e in E))
def V(E):return 1+max((max(e) for e in E),default=-1)
def flowcap(n,E,s,t,limit=4):
    # Bidirectional residual capacities for undirected edge cut.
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
    n=V(E);d={e:flowcap(n,E,*e) for e in set(E) if e[0]!=e[1]}
    assert min(d.values(),default=4)>=2
    return tuple(2 if u==v or d[u,v]>=4 else 4 for u,v in E)

@lru_cache(None)
def allowed(ds):
    if not ds:return ((),)
    return tuple(z for z in product(*ds) if sum(z)==0)
def values(c):return tuple(range(-c,0))+tuple(range(1,c+1))
def factor(varsign,c):
    # factors use global signed orientation; condition sum of signed incident vars=0
    varsign=sorted(varsign)
    z=allowed(tuple(values(c[i]) for i,s in varsign))
    return tuple(i for i,s in varsign),set(tuple(x*s for x,(i,s) in zip(row,varsign)) for row in z)
def join_project(f,g,elim=()):
    va,A=f;vb,B=g
    shared=sorted(set(va)&set(vb));keyA=[va.index(i) for i in shared];keyB=[vb.index(i) for i in shared]
    out=tuple(i for i in sorted(set(va)|set(vb)) if i not in elim)
    loc=[(0,va.index(i)) if i in va else (1,vb.index(i)) for i in out]
    # hash on shared coordinates
    ix=defaultdict(list)
    for b in B:ix[tuple(b[i] for i in keyB)].append(b)
    Z=set()
    for a in A:
        for b in ix.get(tuple(a[i] for i in keyA),()):
            ab=(a,b);Z.add(tuple(ab[k][j] for k,j in loc))
    return out,Z
def project(f,elim):
    v,A=f;ix=[j for j,i in enumerate(v) if i not in elim]
    return tuple(v[j] for j in ix),{tuple(a[j] for j in ix) for a in A}
def relation(E,C,vs,ports):
    # Every factor enforces Kirchhoff on exactly one vertex, with interface edge
    # variables retained. Existential elimination is exact finite relational algebra.
    vs=set(vs);ports=tuple(sorted(ports));inc={v:[] for v in vs}
    internal=[]
    for j,(u,v) in enumerate(E):
        if u==v:continue
        if u in vs and v in vs:internal.append(j)
        if u in vs:inc[u].append((j,1))
        if v in vs:inc[v].append((j,-1))
    FF=[factor(inc[v],C) for v in sorted(vs)]
    pending=set(internal);peak=max(map(lambda f:len(f[1]),FF),default=0)
    while pending:
        # min fill in retained variable scope, then cardinality heuristic
        incs={x:[i for i,f in enumerate(FF) if x in f[0]] for x in pending}
        def cost(x):
            fs=[FF[i] for i in incs[x]];U=set().union(*(set(f[0]) for f in fs))-{x}
            return sum(C[i]==4 for i in U)*3+sum(C[i]==2 for i in U)*2,sum(len(f[1]) for f in fs),x
        x=min(pending,key=cost);ii=incs[x];L=[FF[i] for i in ii]
        assert L
        FF=[f for i,f in enumerate(FF) if i not in ii]
        L.sort(key=lambda f:len(f[1]))
        f=L[0]
        for g in L[1:-1]:f=join_project(f,g)
        if len(L)>1:f=join_project(f,L[-1],(x,))
        else:f=project(f,(x,))
        assert x not in f[0];peak=max(peak,len(f[1]));FF.append(f);pending.remove(x)
    FF.sort(key=lambda f:len(f[1]))
    f=((),{()})
    for g in FF:f=join_project(f,g)
    assert f[0]==ports
    return f[1],peak

def ring(m):
    E=[(4*i+a,4*i+b) for i in range(m) for a,b in combinations(range(4),2)]
    E += [(4*i+2+j,4*((i+1)%m)+j) for i in range(m) for j in range(2)]
    return norm(E)
def petersen():
    return norm([(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])
def K(n):return norm(combinations(range(n),2))
def removed_edges(E,ids):
    return tuple(e for j,e in enumerate(E) if j not in ids),sum((E[i] for i in ids),())
def removed_vertices(E,vs):
    vs=set(vs);R={v:i for i,v in enumerate(x for x in range(V(E)) if x not in vs)}
    out=tuple(R[b if a in vs else a] for a,b in E if (a in vs) != (b in vs))
    return norm((R[a],R[b]) for a,b in E if a in R and b in R),out


@lru_cache(None)
def local_divergences():
    X=set()
    EE=tuple(combinations(range(4),2))
    for fs in product(values(2),repeat=6):
        d=[0]*4
        for (a,b),f in zip(EE,fs):d[a]+=f;d[b]-=f
        X.add(tuple(d))
    return X

STATES=tuple(product(values(2),repeat=2))
@lru_cache(None)
def transfer(local):
    # cycle K4: incoming pair at 0,1, outgoing at 2,3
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
    if not domains:
        yield ();return
    for p in product(*domains[:-1]):
        x=-sum(p)
        if x in domains[-1]:yield p+(x,)
def ring_relation(core,port_edges,port_caps):
    m=V(core)//4;assert core==ring(m)
    # canonical orientation wraps from last cluster to first with sign flipped;
    # transfer coordinates use cyclic orientation instead. Internal domains symmetric.
    loc=[[(j,v%4) for j,v in enumerate(port_edges) if v//4==i] for i in range(m)]
    used=tuple(i for i,L in enumerate(loc) if L)
    R=set();Id=tuple(1<<i for i in range(16));Z=transfer((0,0,0,0))
    for fs in balanced_vectors(tuple(values(c) for c in port_caps)):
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
    return R
def run(name,core,out,cp,op,coreparts=None):

    assert len(cp)==len(op)
    n=V(core);m=V(out)
    # Port order in relation is assembled edge ID, not caller order.
    E=norm(list(core)+[(a+n,b+n) for a,b in out]+[(a,b+n) for a,b in zip(cp,op)])
    C=caps(E);P=tuple(i for i,(a,b) in enumerate(E) if a<n<=b)
    assert len(P)==len(cp)
    if coreparts is None and n%4==0 and core==ring(n//4) and n>=12 and all(C[i]==2 for i,e in enumerate(E) if e[1]<n):
        A=ring_relation(core,tuple(E[i][0] for i in P),tuple(C[i] for i in P));pa='ringDP'
        if n==12 and len(P)==4:
            check,pk=relation(E,C,range(n),P);assert check==A

    elif name.startswith('G12 actual labeled'):
        # exact relabel of G12 first cluster swapping incoming/outgoing pairs.
        iso={0:2,1:3,2:0,3:1,**{i:i for i in range(4,n)}}
        transformed=norm((iso[a],iso[b]) for a,b in core);assert transformed==ring(3)
        assert all(C[i]==2 for i,e in enumerate(E) if e[1]<n)
        A=ring_relation(transformed,tuple(iso[E[i][0]] for i in P),tuple(C[i] for i in P));pa='ringDP after exact relabel'
    elif coreparts:
        # disconnected core components: exact component relations, join on disjoint ports
        f=((),{()});pa=0
        for vs in coreparts:
            pp=tuple(i for i in P if E[i][0] in vs)
            R,pk=relation(E,C,vs,pp);f=join_project(f,(pp,R));pa=max(pa,pk)
        assert f[0]==P;A=f[1]
    else:A,pa=relation(E,C,range(n),P)
    B,pb=relation(E,C,range(n,n+m),P)
    # Whole interface is represented in common canonical orientation, so opposite
    # divergences on the two sides are enforced by equality.
    I=A&B
    # Aggregate divergence by named core vertex; retain signs, not moduli.
    order=sorted(set(cp));pos=[order.index(E[i][0]) for i in P]
    def agg(S):
        R=set()
        for f in S:
            b=[0]*len(order)
            for j,x in zip(pos,f):b[j]+=x
            R.add(tuple(b))
        return R
    X,Y=agg(A),agg(B)
    # Since the core side sees a port tuple only through its aggregate divergence
    # (and fixed independent port domains), this equivalence is exact.
    assert agg(I)==X&Y
    # Two/three interface projections, joined only using total boundary sum.
    mports=len(P)
    cuts=[tuple(range(0,mports//2)),tuple(range(mports//2,mports))]
    if coreparts:
        cuts=[tuple(j for j,i in enumerate(P) if E[i][0] in vs) for vs in coreparts]
    Q=[{tuple(z[j] for j in ix) for z in B} for ix in cuts]
    marginal_counts=[len(q) for q in Q]
    D=Counter({0:1})
    for q in Q:
        s=Counter(map(sum,q))
        nxt=Counter()
        for a,x in D.items():
            for b,y in s.items():nxt[a+b]+=x*y
        D=nxt
    compatible_independent=D[0]
    assert compatible_independent>=len(B)
    # joint sign-negation symmetry, independent exact finite relation check
    assert all(tuple(-x for x in z) in A for z in A)
    assert all(tuple(-x for x in z) in B for z in B)
    digest=lambda S:hashlib.sha256(repr(sorted(S)).encode()).hexdigest()

    # Aggregate intersection can overestimate common edge assignment when ports
    # share a core vertex. Distinguish exact port and aggregate cardinalities.
    Z=agg(I)
    print(name,'n,m',n+m,len(E),'caps core,out,port',
          Counter(C[i] for i,e in enumerate(E) if e[1]<n),
          Counter(C[i] for i,e in enumerate(E) if e[0]>=n),
          Counter(C[i] for i in P),'ports',[(E[i][0],E[i][1]-n) for i in P],
          'sets',len(A),len(B),len(I),'aggregate',len(X),len(Y),len(Z),'peak',pa,pb,'B marginal sizes',marginal_counts,'independent sum0',compatible_independent,'false positives',compatible_independent-len(B),'intersection digest',digest(I),flush=True)
    # port enumeration
    if len(P)==6:
        # All 6! assignments of the outside half-edges to fixed core sockets.
        # Use an exact structural cut classifier after each rewiring. A
        # cut crossing a core edge contains >=4 core edges, checked below.
        # Each noncore edge has a cubic outside endpoint; any surviving
        # bridge forbids every witness; test this equivalence per wiring.
        from itertools import permutations
        from operator import itemgetter
        assert set(caps(core))=={2}
        assert all(C[i]==4 for i,e in enumerate(E) if e[1]>=n)
        sockets=[E[i][0] for i in P]
        tips=[E[i][1] for i in P]
        base=[e for i,e in enumerate(E) if i not in P]
        hist=Counter()
        parts=coreparts or [range(n)]
        which={x:j for j,part in enumerate(parts) for x in part}
        assert set(which)==set(range(n))
        assert all(which[u]==which[v] for u,v in core)
        assert all(flowcap(n,core,part[0],x)==4 for part in parts for x in part[1:])
        @lru_cache(None)
        def small_lambda(collapsed):
            # All cuts smaller than four keep every core part intact.
            # Every outside vertex still has degree three.
            return min(flowcap(len(parts)+m,collapsed,a,b,3) for a,b in set(collapsed))
        profiles=Counter()
        U=set(balanced_vectors((values(4),)*6))
        assert A<=U and B<=U
        small=A if len(A)*2<=len(U) else U-A
        for perm in permutations(range(6)):
            W=base+[(sockets[j],tips[perm[j]]) for j in range(6)]
            deg=Counter(x for e in W for x in e)
            assert all(deg[v]==3 for v in range(n,n+m))
            exactC=tuple(2 if v<n else 4 for u,v in W)
            assert exactC==tuple(C[i] for i in range(len(E)) if i not in P)+(4,)*6
            inv=itemgetter(*(perm.index(j) for j in range(6)))
            hits=sum(inv(x) in B for x in small)
            size=hits if small is A else len(B)-hits
            hist[size]+=1
            Qedges=norm([(len(parts)+u,len(parts)+v) for u,v in out]+
                        [(which[u],len(parts)+v-n) for u,v in W[-6:]])
            lam=small_lambda(Qedges)
            assert lam in (1,2,3) and (size==0)==(lam==1),(name,perm,lam,size,W)
            profiles[lam,size]+=1
        assert sum(hist.values())==720 and len(I) in hist
        print('WIRE',name,sorted(hist.items()))
        print("CONNECTIVITY",name,sorted(profiles.items()))
    if not I:
        print('COUNTEREXAMPLE',E,C,flush=True);raise AssertionError(name)
    return len(A),len(B),len(I)
def main():
    P=petersen()
    # Delete two nonadjacent vertices: correlated 6-port puncture.
    outside,ports=removed_vertices(P,(0,2))
    print('outside P10-vw',outside,ports,flush=True)
    for m in (3,6,9):
        c=ring(m)
        run('P10-vw dispersed ring'+str(m),c,outside,[4*i for i in range(6)] if m>=6 else [0,1,4,5,8,9],ports)
        run('P10-vw grouped ring'+str(m),c,outside,[0,1,2,3,4,5],ports)
    # Actual previous-round JLPT labeling, and repeated core attachment vertices.
    G12=norm([(4*i+a,4*i+b) for i in range(3) for a,b in combinations(range(4),2)] + [(0,4),(1,5),(6,8),(7,9),(10,2),(11,3)])
    run('G12 actual labeled dispersed',G12,outside,[0,1,4,5,8,9],ports)
    run('G12 actual labeled mixed repeated core',G12,outside,[0,0,1,2,4,5],ports)
    # Delete three independent edges: genuinely dependent 6-port outside.
    inds=next(S for S in combinations(range(len(P)),3) if len(set(sum((P[i] for i in S),())))==6)
    ext,ports=removed_edges(P,inds)
    assert len(set(ports))==6
    for m in (3,6,9):
        run('P10-3e ring'+str(m),ring(m),ext,[0,1,4,5,8,9],ports)
    # Two or three JLPT cores sharing one punctured Petersen outside.
    # For three cores, use separately distributed paired ports (2 each).
    for sizes,split in [((3,3),(3,3)),((3,6),(3,3)),((3,3,3),(2,2,2)),((3,6,9),(2,2,2))]:
        c=[];parts=[];cp=[];offset=0
        for m,k in zip(sizes,split):
            g=ring(m);c.extend((a+offset,b+offset) for a,b in g);parts.append(range(offset,offset+4*m))
            cp.extend(offset+i for i in range(k));offset+=4*m
        run('dependent-shared-P10-vw cores'+str(sizes),norm(c),outside,cp,removed_vertices(P,(0,2))[1],parts)
        run('dependent-shared-P10-3e cores'+str(sizes),norm(c),ext,cp,ports,parts)
    # Odd complete block punctures, all actual caps recomputed. Some ports become protected;
    # explicitly retain 4-bound ports in the P10 and other cubic cases above.
    for m in (3,6,9):
        out,po=removed_edges(K(5),(0,7))
        run('K5-2e ring'+str(m),ring(m),out,[0,1,4,5],po)
        out,po=removed_vertices(K(5),(0,))
        run('K5-v ring'+str(m),ring(m),out,[0,1,4,5],po)
    print('PASS',flush=True)
if __name__=='__main__':main()

# Round XC exact planar tension probe; Python stdlib only.
import random,itertools,heapq,collections
rng=random.Random(90091)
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

def main():
 import hashlib,json,time
 wits=[];nodes=0;summary=collections.Counter();peak=0
 def test(name,n,E,W):
  nonlocal nodes,peak
  if not W:return
  clean,dirty=oddwheel_check(n,E,W)
  if clean==0:return
  summary['records']+=1
  summary['clean']+=clean;summary['dirty']+=dirty
  summary['C5']+=sum(len(w)==6 for w in W);summary['C7']+=sum(len(w)==8 for w in W);summary['C9']+=sum(len(w)==10 for w in W)
  summary['shared_wheel_rim_vertices']+=sum(len(w[:-1]) for w in W)-len(set(v for w in W for v in w[:-1]))
  x,k=solve(n,E,span=3,nodecap=20000);nodes+=k
  if isinstance(x,list):summary['span3 SAT']+=1
  else:
   summary['span3 '+('capped' if x=='capped' else 'UNSAT')]+=1
   x,k=solve(n,E,span=4,nodecap=50000);nodes+=k
   if isinstance(x,list):summary['span4 SAT']+=1;print('SPAN4',name,n,len(E),flush=True)
   else:
    summary['span4 '+('capped' if x=='capped' else 'UNSAT')]+=1
    x,k=solve(n,E,nodecap=200000);nodes+=k
    if isinstance(x,list):summary['all integer SAT']+=1;print('UNBOUNDED SAT',name,n,len(E),check(n,E,x),flush=True)
    else:
     summary['all integer '+('capped' if x=='capped' else 'UNSAT')]+=1
     print('HARD',name,n,E,W,x,k,flush=True)
     if x is None:raise SystemExit(3)
  assert isinstance(x,list),name
  assert check(n,E,x)[:2]==(clean,dirty)
  # Equal mod3 forces exact 3-jump on an edge. Its mod6 values
  # distinguish the two sides, exact bipartite witness.
  assert all(x[u]%3!=x[v]%3 or (abs(x[u]-x[v])==3 and x[u]%6!=x[v]%6) for u,v in E)
  peak=max(peak,max(x)-min(x));wits.append((name,n,E,W,x))
 for r,c in [(2,2),(2,3),(3,3),(3,4),(4,4),(4,5),(5,5)]:
  for mode in (0,1,2):
   for j in range(8):test('diskgrid '+str((r,c,mode,j)),*wheel_grid(r,c,mode))
 for r,c in [(3,3),(3,5),(4,4),(4,6),(5,5),(5,7),(6,6),(7,7),(8,8)]:
  for j in range(20):test('sharedrim '+str((r,c,j)),*grid_triang_interlock(r,c))
 print('FINAL',dict(summary),'nodes',nodes,'peak',peak,'max_vertices',max(t[1] for t in wits),flush=True)
 print('WITNESS_SHA256',hashlib.sha256(json.dumps(wits,separators=(',',':')).encode()).hexdigest(),flush=True)


def drift_chain(m):
 # Two-vertex disjoint blocks P_i form a planar chain of edge-sums of K4.
 # Attach a clean parallel 3-edge path along each lower-label edge and
 # odd wheels along two interior pair edges. Edge sums / paths preserve
 # planarity; no endpoint identifications other than the common edge.
 assert m>=4
 E=[];x=[t for i in range(m) for t in (i,i+3)]
 for i in range(m-1):
  E.extend(itertools.combinations(range(2*i,2*i+4),2))
 for i in range(m-1):
  a=2*i;b=2*(i+1);p=len(x);q=p+1
  E.extend([(a,p),(p,q),(q,b)]);x.extend([i+1,i+2])
 W=[]
 for i,k in [(1,5),(2,7)]:
  R=[2*i,2*i+1]+list(range(len(x),len(x)+k-2))
  x.extend(i+1+j%2 for j in range(k-2));h=len(x);x.append(i-1)
  E.extend(zip(R,R[1:]+R[:1]));E.extend((h,v) for v in R);W.append(tuple(R+[h]))
 E=norm(E);n=len(x);assert oddwheel_check(n,E,W)[0]==3*(m-1)
 check(n,E,x);assert max(x)-min(x)==m+2
 # The two vertices in each pair have residue i mod3. A height lift
 # of this residue assignment must place them exactly three apart.
 # Between adjacent pairs all four edges require distance <=4,
 # so their minima differ <=1; residue difference +1 implies +1.
 # This is a proof of exact minimum span m+2, not a bounded search.
 for i in range(m-1):
  assert all(tuple(sorted((u,v))) in E for u in range(2*i,2*i+2) for v in range(2*i+2,2*i+4))
  assert x[2*i]%3==x[2*i+1]%3==i%3
 return n,E,W,x

def drift_test():
 import hashlib,json
 cases=[drift_chain(m) for m in [4,5,6,7,8,9,10,16,24,32,48,64]]
 short=[]
 for n,E,W,x in cases:
  z,k=solve(n,E,span=3)
  assert isinstance(z,list) and check(n,E,z)[2]==3
  short.append(z)
 print('FIXED_RESIDUE_DRIFT',len(cases),'largest span',max(max(x)-min(x) for n,E,W,x in cases),
       'unrestricted span3 witnesses',len(short),'sha256',
       hashlib.sha256(json.dumps(list(zip(cases,short)),separators=(',',':')).encode()).hexdigest())

if __name__=='__main__':main();drift_test()


"""Round XC hybrid integer-flow tests. Standard library only."""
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

# Round XC: Exact cut-localized hybrid probes; no graph libraries.
rng=Random(900317)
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

def random_chords(E,num,mode):
    n=vertices(E);missing=[e for e in combinations(range(n),2) if e not in E]
    if mode=='matching':
        rng.shuffle(missing);used=set();out=[]
        for a,b in missing:
            if a not in used and b not in used:
                used.update([a,b]);out.append((a,b))
                if len(out)==num:break
        return augment(E,out)
    elif mode=='star':
        u=rng.randrange(n);V=[v for v in range(n) if v!=u and tuple(sorted((u,v))) not in E]
        return augment(E,[(u,v) for v in rng.sample(V,min(num,len(V)))])
    elif mode=='K4':
        return augment(E,combinations(rng.sample(range(n),4),2))
    elif mode=='G12':
        V=rng.sample(range(n),12)
        return augment(E,[(V[u],V[v]) for u,v in G12()])
    return augment(E,rng.sample(missing,min(num,len(missing))))

def attach_block(E,G,k):
    # Distinct interface vertices, true exact cut (k=2 or 3);
    # attach to intact graphs rather than replacing ports.
    n=vertices(E);a=rng.sample(range(n),k);b=rng.sample(range(vertices(G)),k)
    return norm(disjoint(E,G)+[(x,n+y) for x,y in zip(a,b)])

def cases():
    base={name:norm(NAMED[name]) for name in ['Petersen','dot2','dot3','Loupekine1','Loupekine2','CelminsSwart1','CelminsSwart2','G52a','G52b','P10dotBlanusa1','P10dotBlanusa2']}
    base['FlowerJ5']=flower(5)
    for name,E in base.items():
        for mode,num in [('random',2),('random',4),('random',6),('matching',4),('star',5),('K4',6)]:
            yield name+'-'+mode+str(num),random_chords(E,num,mode),E
        if vertices(E)>=12:yield name+'-overlay-G12',random_chords(E,24,'G12'),E
        # Protected endpoints created via overlapping dense cores.
        yield name+'-G12-2cut',attach_block(E,G12(),2),E
        yield name+'-G12-3cut',attach_block(E,G12(),3),E
    # Actual cut-sums followed by crossing chords, recompute all cuts.
    for name in ['dot2','FlowerJ5','Loupekine1','CelminsSwart1','G52a']:
        E=base[name];G=base['Petersen']
        for k in [2,3]:
            B=sum2(E,G) if k==2 else sum3(E,G)
            yield name+'-P10-'+str(k)+'sum-chords',random_chords(B,4,'random'),B
            yield name+'-P10-'+str(k)+'sum-matching',random_chords(B,4,'matching'),B
    for k in [2,3]:
        B=base['Petersen']
        for i in range(3):
            B=attach_block(B,G12() if i%2==0 else base['FlowerJ5'],k)
        yield 'chain-'+str(k),B,None
        yield 'chain-'+str(k)+'-coupled',random_chords(B,6,'random'),B

def seeded_orientations(name,E,C,base):
    if base is None:return None
    prefix=name.split('-')[0]
    if prefix not in MOD5:return None
    known=norm(NAMED[prefix])
    if tuple(base)!=known:
        if '-P10-3sum-' not in name:return None
        # sum3 deletes raw position 0 in both cubic inputs.  Thus each
        # retained left-side vertex index is old index minus one.
        oldmap={(u-1,v-1):(u,v) for u,v in known if u!=0}
    else:oldmap={e:e for e in known}
    # Start with one of the known modular flow orientations; independently
    # orient added edges via balanced orientation and randomly reverse those
    # signs. Then use integral augmentation to satisfy the assembled caps.
    old=set(oldmap)
    for mult in [1,2,3,4]:
        f0=lift_mod5(known,[4]*len(known),[(mult*x)%5 for x in MOD5[prefix]])
        ss={e:1 if x>0 else -1 for e,x in zip(known,f0)}
        sig={e:ss[v] for e,v in oldmap.items()}
        for _ in range(128):
            z=balanced_orientation(E)
            sign=[sig[e] if e in old else z[i] for i,e in enumerate(E)]
            f=orientation_flow(E,C,sign)
            if f is not None:return f
            # Occasionally reverse some old edges; exact verification
            # accepts only genuine integer circulation.
            sign=[(-t if e in old and rng.randrange(12)==0 else t) for e,t in zip(E,sign)]
            f=orientation_flow(E,C,sign)
            if f is not None:return f
    return None

def run():
    counts=Counter();dig=hashlib.sha256()
    for name,E,base in cases():
        C=capacities(E);assert C is not None
        if vertices(E)<=12:assert C==brute_caps(E,vertices(E))
        P=protected_without_core(E,C)
        counts['graphs']+=1;counts['protected']+=C.count(2);counts['protected_not_4ec_subgraph']+=P
        counts['mixed']+=int(2 in C and 4 in C);counts['outside_core_graphs']+=int(P>0)
        # Exact positive certificate from orientation + integral maxflow.
        f=None;t=0
        for t in range(100):
            f=orientation_flow(E,C,balanced_orientation(E))
            if f is not None:break
        if f is None:f=seeded_orientations(name,E,C,base)
        if f is None:
            # Search is deliberately bounded; a capped branch is not positive or negative evidence.
            f,nodes=exact(E,C,max_nodes=400)
            counts['exact_nodes']+=nodes
        if f is None:
            print('COUNTEREXAMPLE',name,E,C,flush=True);raise AssertionError(name)
        if f=='capped':
            counts['capped']+=1
            print('CAPPED',name,'n',vertices(E),'m',len(E),'protected',C.count(2),'outside',P,flush=True)
            continue
        verify(E,C,f);counts['certified']+=1
        dig.update(repr((name,E,C,P,tuple(f))).encode())
        counts['orientation_trials']+=t+1
        print('HYBRID',name,vertices(E),len(E),C.count(2),P,'witness',tuple(f),flush=True)
    assert counts['certified']==counts['graphs'] and counts['graphs']==131
    assert counts['mixed']==131 and counts['protected_not_4ec_subgraph']==656
    assert dig.hexdigest()=='fd705092263ede6f711fc79826e0869f927088b61f839019d655be4634351e29'
    print('HYBRID XC',dict(sorted(counts.items())),dig.hexdigest(),flush=True)
if __name__=='__main__':run()
print("Round XC replay PASS")
```
