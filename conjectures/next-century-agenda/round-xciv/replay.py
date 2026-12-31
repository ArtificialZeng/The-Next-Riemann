"""
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
"""
if not __debug__:raise RuntimeError("assertions required")
from pathlib import Path
import hashlib,sys,itertools,collections,functools
from itertools import combinations,product
FULL='--full' in sys.argv
args=[x for x in sys.argv[1:] if x!='--full']
BASE=Path(args[0]) if args else Path(__file__).resolve().parent.parent
p=BASE/'round-xciii/replay.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='748714479ec3e0ac63ee4c3c54f5f597b1c9492f16c00c688f74b877cfa3a3e6'
scope={'__name__':'prior93','__file__':str(p)}
old=sys.argv[:];sys.argv=['prior93',str(BASE)];exec(compile(p.read_text(),str(p),'exec'),scope);sys.argv=old
globals().update({k:v for k,v in scope.items() if not k.startswith('__')})

def parity(E,T,detail=False):
 n=1+max(map(max,E));U=(1<<len(E))-1
 A,B,C=T;d1=A^B^C;d0=U^(A|B|C)
 assert not (A&B&C)
 par=list(range(n));sz=[1]*n
 def root(a):
  while par[a]!=a:a=par[a]
  return a
 for e in indices(d1):
  a,b=map(root,E[e])
  if a!=b:
   if sz[a]<sz[b]:a,b=b,a
   par[b]=a;sz[a]+=sz[b]
 q=[0]*n
 for e in indices(d0):
  a,b=map(root,E[e]);q[a]^=1;q[b]^=1
 if detail:
  return [tuple(v for v in range(n) if root(v)==a) for a in range(n) if q[a]]
 return not any(q)

def profile(E,F):
 # all 20 labeled triples; complementary triples have identical parity.
 n=0;good=[]
 for t in combinations(range(1,6),2):
  A=(0,)+t
  yes=parity(E,[F[i] for i in A])
  if yes:n+=2;good.extend([A,tuple(i for i in range(6) if i not in A)])
 return n,good

# Independent complete enumeration cross-check (same exact deficit recursion
# separately implemented in C++). --full recomputes these via pure Python.
EXPECTED_HEAVY={
 'Goldberg5':{0:1708,2:10320,4:39825,6:80515,8:116235,10:115342,12:81350,14:40860,16:34410,18:10100,20:10355},
 'Generated_graphs.36.06.sn.cyc4.g6#1':{2:792,4:6408,6:49392,8:229104,10:335052,12:438204,14:69012,16:61812,20:197296},
 'Generated_graphs.38.06.sn.cyc4.g6#1':{0:120,2:1940,4:11508,6:32052,8:49132,10:57340,12:51628,14:24876,16:10804,18:1144,20:6216},
 'PM5-Fig1-46':{0:16976,2:62832,4:66048,6:87488,8:65872,10:25328,12:20720,14:28816,16:5952,18:6912,20:10496}}
def exhaustive(name,E,maxcovers=None):
 E=norm(E);P=pm_list(E);rows,stats=covers(E,P)
 H=collections.Counter();seen=set();firstbad=None
 @functools.lru_cache(maxsize=300000)
 def parcached(T):return parity(E,T)
 for R in rows:
  assert R not in seen;seen.add(R)
  F=[P[j] for j in R]
  # Each generated PM is a matching; exact bitwise cover counters.
  once=twice=0
  for x in F:
   assert not x&twice
   twice|=once&x;once^=x
  assert twice==(1<<len(E))-1 and once==0
  k=2*sum(parcached(tuple(F[i] for i in (0,)+t)) for t in combinations(range(1,6),2));H[k]+=1
  if not k and firstbad is None:
   firstbad=R
   print('BLOCKED COVER',name,'PM indices',R,'component certificates',[(t,parity(E,[F[i] for i in t],True)) for t in combinations(range(6),3)],flush=True)
  if maxcovers and len(seen)>=maxcovers:
   print('PREFIX ONLY',name,len(P),len(seen),sorted(H.items()),flush=True);return H
 assert len(seen)>0
 if name in EXPECTED_HEAVY:assert H==EXPECTED_HEAVY[name]
 print('EXHAUSTIVE',name,'vertices',1+max(map(max,E)),'PM',len(P),'BF',len(seen),'histogram',sorted(H.items()),'blocked',H[0],flush=True)
 assert any(k>0 for k in H),('GRAPH COUNTEREXAMPLE',name,E)
 return H

def exact_index(E):
 P=pm_list(E);U=(1<<len(E))-1
 # Cover by at most four PMs: exact branch on uncovered edge, no repeated PM useful.
 inv=[[x for x in P if x>>e&1] for e in range(len(E))]
 ib=[sum(1<<i for i,x in enumerate(P) if x>>e&1) for e in range(len(E))]
 @functools.lru_cache(None)
 def rec(mask,k):
  if mask==U:return ()
  if not k:return None
  if (U^mask).bit_count()>k*(len(E)//3):return None
  if k==1:
   v=(1<<len(P))-1
   for e in indices(U^mask):
    v &= ib[e]
    if not v:return None
   return (P[next(indices(v))],)
  e=min(indices(U^mask),key=lambda e:len(inv[e]))
  for x in inv[e]:
   z=rec(mask|x,k-1)
   if z is not None:return (x,)+z
  return None
 for k in (3,4):
  z=rec(0,k)
  if z is not None:
   return k,[list(indices(x)) for x in z],len(P),rec.cache_info().currsize
 # confirm 5-cover, not only lower bound
 z=rec(0,5)
 return (5,[list(indices(x)) for x in z],len(P),rec.cache_info().currsize) if z is not None else (6,None,len(P),rec.cache_info().currsize)
def unioncover(E,C):
 n=1+max(map(max,E))
 assert all(sorted(v for i in c for v in E[i])==list(range(n)) for c in C)
 assert set().union(*(set(c) for c in C))==set(range(len(E)))
def digon_lift_any(E,C,edge):
 n=1+max(map(max,E));out=[[] for _ in C]
 a,b=E[edge]
 rec=[(e,i) for i,e in enumerate(E) if i!=edge]+[(tuple(sorted((a,n))),-1),(tuple(sorted((b,n+1))),-2),((n,n+1),-3),((n,n+1),-4)]
 rec.sort();F=tuple(e for e,i in rec);I={i:j for j,(e,i) in enumerate(rec)}
 assert F==digons(E,{edge})
 for i,(a,b) in enumerate(E):
  if i!=edge:
   j=I[i]
   for r,c in enumerate(C):
    if i in c:out[r].append(j)
  else:
   x=I[-1];y=I[-2];z=min(I[-3],I[-4])
   other=[r for r,c in enumerate(C) if i not in c];assert len(other)>=2
   for r,c in enumerate(C):
    if i in c:out[r]+=[x,y]
   # distribute both internal parallel IDs among rows not using the old edge
   if len(C)==6:
    assert len(other)==4
    for k,r in enumerate(other):out[r].append(z+k//2)
   else:
    for k,r in enumerate(other):out[r].append(z+(k>0))
 unioncover(F,out)
 return F,out
def index_family():
 for name,E,C6,wanted in [
   ('P10',petersen(),DATA['Petersen']['matchings'],{10,22,26,28,30,34,36,38,42,44,46,50,54}),
   ('W34',decode_g6(SOURCE_G6['pm5']['PM5-Fig1-34']),CERTIFICATES['PM5-Fig1-34',34][0][2],{34,36,38,42,44,46,50,54})]:
  p,C5,pm,nodes=exact_index(E);assert p==5
  print('BASE EXACT INDEX5',name,pm,nodes,flush=True)
  for n in range(1+max(map(max,E)),max(wanted)+1,2):
   if n in wanted:
    unioncover(E,C5);verify_matching_cover(E,C6)
    F=[sum(1<<i for i in row) for row in C6];k,_=profile(E,F);assert k>0
    print('DIGON FAMILY exact index5',name,n,'2-cut' if n>min(wanted) else 'base','BF feasible',k,'five cover lengths',[len(z) for z in C5],flush=True)
   if n==max(wanted):break
   # same occurrence insertion for all rows; lower bound by PM projection
   F,D5=digon_lift_any(E,C5,0);F2,D6=digon_lift_any(E,C6,0);assert F==F2
   E,C5,C6=F,D5,D6
def overlap_screen(name,E):
 P=pm_list(E);p,c,_,_=exact_index(E)
 if p>4:return
 if p==3:
  print('CLASS1 index3',name,flush=True);return
 U=(1<<len(E))-1;seen=set();tested=0
 # iterate four covers via uncovered-edge recursion, deduplicate sorted rows
 inv=[[x for x in P if x>>e&1] for e in range(len(E))]
 def walk(mask,C):
  if mask==U:
   if len(C)==4:yield tuple(sorted(C))
   return
  if len(C)>=4:return
  e=min(indices(U^mask),key=lambda e:len(inv[e]))
  for x in inv[e]:yield from walk(mask|x,C+[x])
 for Q in walk(0,[]):
  if Q in seen:continue
  seen.add(Q)
  for T in combinations(Q,3):
   if all(x&y==0 for x,y in combinations(T,2)):continue
   tested+=1
   a,b,c=T;two=(a&b)|(a&c)|(b&c);one=a^b^c;zero=U^(a|b|c)
   assert not a&b&c
   valid=[x for x in P if not x&two]
   good=False
   for x in valid:
    for y in valid:
     if (x&y)&one:continue
     if zero&~(x|y):continue
     z=(zero&~(x&y))|(one&~(x|y))
     if z in valid:good=True;break
    if good:break
   if not good:
    print('FOUR-COVER OVERLAP NO BF COMPLETION',name,'four indices',[P.index(x) for x in Q],'triple',[P.index(x) for x in T],'tested',tested,flush=True)
    return
 print('FOUR-COVER OVERLAP ALL EXTEND',name,len(seen),tested,flush=True)
def windmill(inputs,ec=(0,0,0)):
    # source Fig2: three adjacent-vertex-deleted blocks and ten connector vertices.
    blocks=[];ports=[];rows=[];off=0
    for (E,C),e in zip(inputs,ec):
        x,y=E[e];R={v:off+i for i,v in enumerate(v for v in range(1+max(map(max,E))) if v not in (x,y))}
        pe=[j for v in (x,y) for j,f in enumerate(E) if v in f and j!=e]
        pp=[R[next(v for v in E[j] if v not in (x,y))] for j in pe]
        ports.append(pp)
        blocks.append([(R[a],R[b],j) for j,(a,b) in enumerate(E) if a in R and b in R])
        rows.append([sum(1<<r for r in range(6) if j in C[r]) for j in pe])
        off+=len(R)
    # enumerate all distinct permuted port profiles, preserving row assignment.
    choices=[]
    for i in range(3):
        D={}
        for p in itertools.permutations(range(6)):
            b=tuple(sum(1<<r for r in range(6) if mask>>p[r]&1) for mask in rows[i])
            D.setdefault(b,p)
        choices.append(D)
    def valid(B):
        UC=[]
        for i in range(3):
            j=(i+1)%3;k=(i+2)%3
            a,b=B[j][0],B[k][2];c,d=B[j][1],B[k][3]
            if a&b or c&d:return
            A=63^(a|b);D=63^(c|d)
            if A&D:return
            UC.append(63^(A|D))
        if UC[0]&UC[1] or UC[0]&UC[2] or UC[1]&UC[2]:return
        return UC
    answer=None
    for b1,b2 in product(choices[1],choices[2]):
        B=(tuple(rows[0]),b1,b2);u=valid(B)
        if u is not None:answer=(B,u);break
    if answer is None:return
    B,u=answer;perm=[tuple(range(6)),choices[1][B[1]],choices[2][B[2]]]
    F=[];R=[]
    def append(a,b,z):
        F.append(tuple(sorted((a,b))));R.append(z)
    for i,((E,C),L) in enumerate(zip(inputs,blocks)):
        for a,b,j in L:append(a,b,sum(1<<r for r in range(6) if j in C[perm[i][r]]))
    for i in range(3):
        a,b,c=off+3*i,off+3*i+1,off+3*i+2;j=(i+1)%3;k=(i+2)%3
        append(a,ports[j][0],B[j][0]);append(a,ports[k][2],B[k][2])
        append(b,ports[j][1],B[j][1]);append(b,ports[k][3],B[k][3])
        append(a,c,63^(B[j][0]|B[k][2]));append(b,c,63^(B[j][1]|B[k][3]))
        append(c,off+9,u[i])
    T=sorted(zip(F,R));F=tuple(e for e,z in T);C=[[i for i,(e,z) in enumerate(T) if z>>r&1] for r in range(6)]
    verify_matching_cover(F,C);return F,C
def cyclic4_check(E):
 n=1+max(map(max,E));B=[0]*n;adj=[[] for _ in range(n)]
 for i,(a,b) in enumerate(E):B[a]|=1<<i;B[b]|=1<<i;adj[a].append(b);adj[b].append(a)
 par={0:None};order=[0]
 for a in order:
  for b in adj[a]:
   if b not in par:par[b]=a;order.append(b)
 assert len(order)==n
 for a in order[:0:-1]:B[par[a]]^=B[a]
 h=collections.Counter()
 for k in (1,2,3):
  for S in combinations(B[1:],k):
   c=functools.reduce(int.__xor__,S).bit_count()
   if c<=3:h[c]+=1
 assert h=={3:n},h
 return dict(h)
def wind_family():
 P=petersen();C=DATA['Petersen']['matchings'];Q=decode_g6(SOURCE_G6['pm5']['PM5-Fig1-34']);QC=CERTIFICATES['PM5-Fig1-34',34][0][2]
 for name,I in [('W34-from-P10',(P,C)),('W58-from-W34',(Q,QC))]:
  g=windmill([I,(P,C),(P,C)]);assert g is not None
  E,C0=g;F=[sum(1<<i for i in c) for c in C0];k,_=profile(E,F);assert k>0
  print('WINDMILL source arXiv:1301.6926 Cor8',name,1+max(map(max,E)),len(E),'cyclic cut counts',cyclic4_check(E),'index5 by source theorem','BF feasible',k,flush=True)
def main94():
 index_family()
 wind_family()
 for name,E in [('Blanusa',norm(DATA['dot2']['edges'])),('Flower5',flower(5)),('G22',triangle_expand(petersen(),{1,3,4,5,6,7})),('CelminsSwart',norm(DATA['CelminsSwart1']['edges'])),('DoubleStar',HARD_GRAPHS['DoubleStar']),('Goldberg5',HARD_GRAPHS['Goldberg5'])]:
  overlap_screen(name,E)
 for name in ('flower7',):
  exhaustive(name,norm(DATA[name]['edges']))
 for name in ('DoubleStar','Goldberg5'):
  exhaustive(name,HARD_GRAPHS[name],None if FULL or name!='Goldberg5' else 3000)
 for name,g in list(SOURCE_G6['hog'].items())[:4]:
  exhaustive(name,decode_g6(g),None if FULL or '28.' in name or '30.' in name else 3000)
 for name,g in SOURCE_G6['pm5'].items():
  E=decode_g6(g)
  print('INDEX',name,exact_index(E),flush=True)
  exhaustive(name,E,None if FULL or '34' in name else 3000)
 # Exact graph-level obstruction to arbitrary frozen-cover extension.
 E=HARD_GRAPHS['Goldberg5'];P=pm_list(E);R=(31,90,313,403,516,569);F=[P[i] for i in R]
 verify_matching_cover(E,[list(indices(z)) for z in F])
 assert profile(E,F)[0]==0
 print('GOLDBERG5 BLOCKED all20 fixed cover',R,'components',[(t,parity(E,[F[i] for i in t],True)) for t in combinations(range(6),3)],flush=True)
 for name,R in [('Generated_graphs.38.06.sn.cyc4.g6#1',(17,98,222,255,286,320)),('PM5-Fig1-46',(33,178,351,387,559,604))]:
  E=decode_g6((SOURCE_G6['pm5'] if name.startswith('PM5') else SOURCE_G6['hog'])[name]);P=pm_list(E);F=[P[i] for i in R]
  verify_matching_cover(E,[list(indices(z)) for z in F]);assert profile(E,F)[0]==0
  print('EXPLICIT BLOCKED all20',name,R,flush=True)

def net94_fills(E,F,ports):
 """Exact affine GF(2) J projections, retaining one actual J per joint state.
 F is designated triple of matching bitsets; ports lists edge occurrence IDs.
 Every non-tree D1 edge is a free bit; reversing the tree order forces all
 tree edges. The cycle-basis projection update enumerates the complete
 projected affine space, not a sample, and stores one full witness."""
 n=1+max(map(max,E));U=(1<<len(E))-1
 A,B,C=F;d0=U^(A|B|C);d1=A^B^C
 assert not A&B&C
 adj=[[] for _ in range(n)];demand=[0]*n
 for e in indices(d0):
  a,b=E[e];demand[a]^=1;demand[b]^=1
 for e in indices(d1):
  a,b=E[e];adj[a].append((b,e));adj[b].append((a,e))
 parent={};tree=set();order=[]
 for root in range(n):
  if root in parent:continue
  parent[root]=None;order.append(root);q=[root]
  while q:
   a=q.pop()
   for b,e in adj[a]:
    if b in parent:continue
    parent[b]=(a,e);tree.add(e);order.append(b);q.append(b)
 def complete(non_tree,dem):
  dem=dem.copy();X=non_tree
  for e in indices(non_tree):
   a,b=E[e];dem[a]^=1;dem[b]^=1
  for v in reversed(order):
   if parent[v] is None:
    if dem[v]:return None
   elif dem[v]:
    a,e=parent[v];X^=1<<e;dem[a]^=1
  return X
 base=complete(0,demand)
 if base is None:return {}
 base|=d0
 assert parity(E,F)
 free=[e for e in indices(d1) if e not in tree]
 basis=[complete(1<<e,[0]*n) for e in free]
 proj=lambda X:sum(((X>>e)&1)<<i for i,e in enumerate(ports))
 out={proj(base):base}
 for q in basis:
  assert q is not None
  dq=proj(q)
  for x,Y in list(out.items()):out.setdefault(x^dq,Y^q)
 for x,J in out.items():
  assert proj(J)==x and J&d0==d0 and not J&~(d0|d1)
  ev=[0]*n
  for e in indices(J):
   a,b=E[e];ev[a]^=1;ev[b]^=1
  assert not any(ev)
 return out

def net94_profiles(E,M,caps):
 """All 720 row permutations on a whole block, preserving correlated interfaces."""
 ports=[e for cap in caps for e in cap];assert len(set(ports))==len(ports)
 F=[sum(1<<e for e in m) for m in M]
 verify_matching_cover(E,M)
 # exact parity projections depend only on unordered designated front triple
 fill={t:net94_fills(E,[F[i] for i in t],ports) for t in combinations(range(6),3)}
 out={}
 for p in itertools.permutations(range(6)):
  R=[F[i] for i in p];T=tuple(sorted(p[:3]))
  mask=[sum(((r>>e)&1)<<i for i,r in enumerate(R)) for e in ports]
  for Jbits,J in fill[T].items():
   key=tuple((m,(Jbits>>i)&1) for i,m in enumerate(mask))
   out.setdefault(key,(R,J))
 return out

def net94_edges(name):
 return decode_g6(SOURCE_G6['pm5'][name]) if name=='PM5-Fig1-34' else norm(DATA[name]['edges'])

def net94_make_block(name,caps):
 E=net94_edges(name);n=1+max(map(max,E))
 cert=CERTIFICATES[(name,n)][0]
 assert cert is not None
 M=cert[2]
 cap_edges=[];ends=[]
 for kind,idx in caps:
  if kind==2: cap_edges.append((idx,));ends.append(tuple(E[idx]))
  else:
   inc=tuple(e for e,uv in enumerate(E) if idx in uv)
   assert len(inc)==3
   cap_edges.append(inc);ends.append(tuple(next(v for v in E[e] if v!=idx) for e in inc))
 # no shared edge occurrences, no cap vertices on another cap
 removed={idx for kind,idx in caps if kind==3}
 assert all(not removed.intersection(vs) for vs in ends)
 return E,M,caps,cap_edges,ends

def net94_topology(blocks,links):
 """Build the graph even when the particular cover profiles are incompatible."""
 vertex={}
 for i,(E,M,caps,ce,ends) in enumerate(blocks):
  removed={idx for kind,idx in caps if kind==3}
  for v in range(1+max(map(max,E))):
   if v not in removed:vertex[i,v]=len(vertex)
 Enew=[]
 for i,(E,M,caps,ce,ends) in enumerate(blocks):
  deleted={e for cap in ce for e in cap}
  Enew.extend(tuple(sorted((vertex[i,u],vertex[i,v]))) for e,(u,v) in enumerate(E) if e not in deleted)
 used=set()
 for i,a,j,c,p in links:
  assert (i,a) not in used and (j,c) not in used
  used.update(((i,a),(j,c)))
  ui=blocks[i][4][a];vj=blocks[j][4][c]
  assert len(ui)==len(vj)==len(p) and sorted(p)==list(range(len(p)))
  Enew.extend(tuple(sorted((vertex[i,ui[x]],vertex[j,vj[p[x]]]))) for x in range(len(p)))
 assert len(used)==sum(len(b[2]) for b in blocks)
 adj=[[] for _ in vertex]
 for e,(u,v) in enumerate(Enew):
  assert u!=v
  adj[u].append((v,e));adj[v].append((u,e))
 assert all(len(a)==3 for a in adj)
 for e,(u,v) in enumerate(Enew):
  seen={u};q=[u]
  while q:
   x=q.pop()
   for y,k in adj[x]:
    if k!=e and y not in seen:seen.add(y);q.append(y)
  assert v in seen and len(seen)==len(vertex)
 return Enew,len(vertex)

def net94_join(blocks,links):
 """links: (block, local cap, block, local cap, port permutation).
 Exact fixed-cover CSP. Reject inconsistent profile combinations with no
 per-interface relabeling. If compatible, construct and check the entire graph."""
 graph,nvertices=net94_topology(blocks,links)
 profiles=[net94_profiles(E,M,ce) for E,M,caps,ce,ends in blocks]
 offsets=[[sum(map(len,ce[:i])) for i in range(len(ce))] for E,M,caps,ce,ends in blocks]
 def sub(b,c,state):return state[offsets[b][c]:offsets[b][c]+len(blocks[b][3][c])]
 # Pairwise projections forget correlations, while the full search below does not.
 pairwise=[]
 for i,a,j,c,p in links:
  S={sub(i,a,k) for k in profiles[i]}
  T={sub(j,c,k) for k in profiles[j]}
  if len(blocks[i][3][a])==3:T={tuple(w[p[x]] for x in range(3)) for w in T}
  pairwise.append(bool(S&T))
 # link constraints compare full six-bit labeled masks and scalar parity bits
 def compatible(b,k,assignment):
  for i,a,j,c,p in links:
   if i==b and j in assignment:
    z=sub(b,a,k);w=sub(j,c,assignment[j])
    if len(z)==1:
     if z!=w:return False
    elif any(z[x]!=w[p[x]] for x in range(3)):return False
   if j==b and i in assignment:
    z=sub(i,a,assignment[i]);w=sub(b,c,k)
    if len(z)==1:
     if z!=w:return False
    elif any(z[x]!=w[p[x]] for x in range(3)):return False
  return True
 nodes=0
 def search(A):
  nonlocal nodes
  nodes+=1
  if len(A)==len(blocks):return A
  options=[(i,[k for k in profiles[i] if compatible(i,k,A)]) for i in range(len(blocks)) if i not in A]
  b,ks=min(options,key=lambda q:len(q[1]))
  for k in ks:
   z=search(A|{b:k})
   if z is not None:return z
  return None
 A=search({})
 if A is None:return False,[len(p) for p in profiles],nodes,(nvertices,len(graph)),pairwise
 # reconstruct actual joined edges, six matching rows and parity fill
 vertex={}
 for i,(E,M,caps,ce,ends) in enumerate(blocks):
  removed={x for kind,x in caps if kind==3}
  for v in range(1+max(map(max,E))):
   if v not in removed:vertex[i,v]=len(vertex)
 Enew=[];masks=[];bits=[]
 def add(u,v,m,j):
  assert u!=v
  Enew.append(tuple(sorted((u,v))));masks.append(m);bits.append(j)
 for i,(E,M,caps,ce,ends) in enumerate(blocks):
  R,J=profiles[i][A[i]];deleted={e for cap in ce for e in cap}
  for e,(u,v) in enumerate(E):
   if e not in deleted:
    add(vertex[i,u],vertex[i,v],sum(((r>>e)&1)<<k for k,r in enumerate(R)),(J>>e)&1)
 used=set()
 for i,a,j,c,p in links:
  assert (i,a) not in used and (j,c) not in used
  used.update(((i,a),(j,c)))
  z=sub(i,a,A[i]);w=sub(j,c,A[j])
  ui=blocks[i][4][a];vj=blocks[j][4][c]
  if len(z)==1:
   assert z==w
   for x in range(2):add(vertex[i,ui[x]],vertex[j,vj[p[x]]],*z[0])
  else:
   assert len(z)==3
   for x in range(3):
    assert z[x]==w[p[x]]
    add(vertex[i,ui[x]],vertex[j,vj[p[x]]],*z[x])
 assert len(used)==sum(len(b[2]) for b in blocks)
 Mnew=[[e for e,m in enumerate(masks) if m>>k&1] for k in range(6)]
 verify_matching_cover(Enew,Mnew)
 deg=[0]*len(vertex);ev=[0]*len(vertex)
 for e,(u,v) in enumerate(Enew):
  deg[u]+=1;deg[v]+=1
  if bits[e]:ev[u]^=1;ev[v]^=1
  a=(masks[e]&7).bit_count()
  assert a<=2 and (a!=0 or bits[e]) and (a!=2 or not bits[e])
 assert set(deg)=={3} and not any(ev)
 # verify explicit parity with a second independent algorithm on the sewn graph
 assert parity(Enew,[sum(1<<e for e in Mnew[k]) for k in range(3)])
 # independent connectivity/bridgeless check on actual edge occurrences
 adj=[[] for _ in vertex]
 for e,(u,v) in enumerate(Enew):adj[u].append((v,e));adj[v].append((u,e))
 for e in range(len(Enew)):
  v,w=Enew[e];seen={v};q=[v]
  while q:
   x=q.pop()
   for y,k in adj[x]:
    if k!=e and y not in seen:seen.add(y);q.append(y)
  assert w in seen
  if e==0:assert len(seen)==len(vertex)
 assert Enew==graph
 return True,[len(p) for p in profiles],nodes,(len(vertex),len(Enew)),pairwise

def reroute94(blocks,L):
 # Change the first CS1 block cover, never the underlying graph.
 E,M,caps,ce,ends=blocks[0]
 P=pm_list(E)
 R=(1,13,24,36,42,52) if len(blocks)==3 else (1,3,17,30,49,55)
 Q=[list(indices(P[i])) for i in R]
 T=[(E,Q,caps,ce,ends)]+blocks[1:]
 result=net94_join(T,L)
 assert result[0] and net94_topology(T,L)==net94_topology(blocks,L)
 print('REPAIRED by replacing CS1 cover',R,result,flush=True)

def networks94():
 E=norm(DATA['CelminsSwart1']['edges']);P=pm_list(E)
 # Fixed cover incompatibility: all labeled states are projected jointly; no
 # compatible cap edge, despite each individual cover possessing a fill.
 M1=[list(indices(P[i])) for i in (1,13,24,36,42,52)]
 M2=[list(indices(P[i])) for i in (3,13,24,35,42,52)]
 A=net94_profiles(E,M1,[(10,)])
 B=net94_profiles(E,M2,[(15,)])
 assert A and B and not A.keys()&B.keys()
 assert {(m&7).bit_count() for ((m,j),) in A}=={1}
 assert {(m&7).bit_count() for ((m,j),) in B}=={0,2}
 print('FIXED 2-CUT MISMATCH CS1',len(A),len(B),'states disjoint; not graph level',flush=True)
 mismatch=[(E,M1,[(2,10)],[(10,)],[tuple(E[10])]),(E,M2,[(2,15)],[(15,)],[tuple(E[15])])]
 mm=net94_join(mismatch,[(0,0,1,0,(0,1))])
 assert not mm[0] and mm[4]==[False]
 reroute94(mismatch,[(0,0,1,0,(0,1))])
 print('FIXED 2-CUT MISMATCH graph',mm,flush=True)
 # For each block choose genuinely disjoint cap locations. The following
 # constructions have 2/3 cuts, multiple interfaces and joined connectedness.
 names=['CelminsSwart1','Petersen','PM5-Fig1-34']
 def caps_for(name,kinds):
  E=net94_edges(name);n=1+max(map(max,E));used=set();removed=set();caps=[]
  for kind in kinds:
   if kind==2:
    candidates=[(i,{i}) for i in range(len(E))]
   else:
    candidates=[(v,{e for e,uv in enumerate(E) if v in uv}) for v in range(n)]
   for i,t in candidates:
    if used&t:continue
    if kind==2 and removed.intersection(E[i]):continue
    if kind==3 and any(removed.intersection(E[e]) for e in t):continue
    used|=t;caps.append((kind,i))
    if kind==3:removed.add(i)
    break
   else:raise AssertionError((name,kinds,caps))
  return caps
 # individual fixed BF cover choices, not exhaustive existential graph search
 for kind in (2,3):
  for skeleton,nm,degree in [('chain',names,[1,2,1]),('ring',names,[2,2,2]),
                             ('branch',['CelminsSwart1','Petersen','PM5-Fig1-34','CelminsSwart1'],[3,1,1,1])]:
   blocks=[net94_make_block(name,caps_for(name,[kind]*d)) for name,d in zip(nm,degree)]
   p=tuple(range(kind))
   if skeleton=='chain':links=[(0,0,1,0,p),(1,1,2,0,p)]
   elif skeleton=='ring':links=[(0,0,1,0,p),(1,1,2,0,p),(2,1,0,1,p)]
   else:links=[(0,i,i+1,0,p) for i in range(3)]
   # Try fixed identity and simultaneous nontrivial port reversals, while
   # respecting one common labeling across every cap of a block.
   for reverse in (False,True):
    pp=tuple(reversed(p)) if reverse else p
    L=[(i,a,j,c,pp) for i,a,j,c,_ in links]
    result=net94_join(blocks,L)
    print('NETWORK',kind,skeleton,'reverse' if reverse else 'identity',nm,result,flush=True)
    expected=not (kind==3 and reverse and skeleton in ('ring','branch'))
    assert result[0]==expected and all(result[4])
    if not result[0]:reroute94(blocks,L)
 # mixed interface chain
 kinds=[[2],[2,3],[3]]
 blocks=[net94_make_block(name,caps_for(name,ks)) for name,ks in zip(names,kinds)]
 mixed=net94_join(blocks,[(0,0,1,0,(0,1)),(1,1,2,0,(0,1,2))])
 assert mixed[0] and all(mixed[4])
 print('NETWORK mixed chain',mixed,flush=True)

# Exact interface profiles of opened covers. A signature stores each row's
# entire boundary mask (not a separate orbit per port), then the fill bits.
def open94(E,removed):
 K=set(range(max(map(max,E))+1))-set(removed)
 D=[i for i,(u,v) in enumerate(E) if (u in K)^(v in K)]
 I=[i for i,(u,v) in enumerate(E) if u in K and v in K]
 assert len(D)==len(removed)+2
 return K,I,D
def profile94(E,part,F):
 K,I,D=part
 support=set();failed=0
 out=[u if u in K else v for u,v in [E[i] for i in D]]
 W=[sum(1<<i for i,x in enumerate(D) if row>>x&1) for row in F]
 for T in combinations(range(6),3):
  P=sorted(W[i] for i in T);Q=sorted(W[i] for i in range(6) if i not in T)
  A,B,C=[F[i] for i in T];ones=A^B^C;covered=A|B|C
  groups={v:1<<v for v in K}
  rhs=0
  for i in I:
   u,v=E[i]
   if ones>>i&1:
    g=groups[u]|groups[v]
    for t in indices(g):groups[t]=g
   elif not covered>>i&1:rhs^=(1<<u)|(1<<v)
  t=0;free=[]
  for j,i in enumerate(D):
   if not covered>>i&1:
    t|=1<<j;rhs^=1<<out[j]
   if ones>>i&1:free.append(j)
  feasible=False
  need=sorted(set(groups.values()))
  for code in range(1<<len(free)):
   b=rhs;fill=t
   for j in indices(code):
    b^=1<<out[free[j]];fill|=1<<free[j]
   if all((b&g).bit_count()%2==0 for g in need):
    feasible=True;support.add((*P,*Q,fill))
  failed+=not feasible
 return support,failed

def joined94(X,Y,p):
 # Reorder the entire right profile before matching. Rows can be aligned
 # by a single permutation within each half precisely when signatures agree.
 q=[sum(1<<i for i,v in enumerate(p) if z>>v&1) for z in range(1<<len(p))]
 for a,b,c,d,e,f,t in Y:
  if (*sorted((q[a],q[b],q[c])),*sorted((q[d],q[e],q[f])),q[t]) in X:return True
 return False
def expand94(E,part,F,seed,steps):
 import random
 K,I,D=part
 rng=random.Random(seed)
 inc={v:[i for i,e in enumerate(E) if v in e] for v in K}
 U=sum(1<<i for i in I+D)
 rows=[f&U for f in F]
 for _ in range(steps):
  i,j=rng.sample(range(6),2)
  diff=rows[i]^rows[j]
  if not diff:continue
  Q=[rng.choice(list(indices(diff)))];R=1<<Q[0]
  for e in Q:
   for v in E[e]:
    if v in K:
     for p in inc[v]:
      if (diff&~R)>>p&1:R|=1<<p;Q.append(p)
  rows[i]^=R;rows[j]^=R
  yield tuple(sorted(rows))

def pole_valid94(E,part,f):
 K,I,D=part
 for v in K:
  A=sum(1<<i for i,e in enumerate(E) if v in e)
  assert all((A&r).bit_count()==1 for r in f)
 assert all(sum(r>>i&1 for r in f)==2 for i in I+D)

def polecrucible94():
 names=['CelminsSwart1','CelminsSwart2','Loupekine1','Loupekine2','Petersen','W34']
 pool={}
 for name in names:
  E=norm(DATA[name]['edges']) if name!='W34' else norm(decode_g6(SOURCE_G6['pm5']['PM5-Fig1-34']))
  L=pm_list(E);F=[]
  for R in itertools.islice(covers(E,L)[0],32):F.append(tuple(L[i] for i in R))
  if name=='CelminsSwart1':F.extend(tuple(L[i] for i in R) for R in [(4,12,22,31,45,49),(6,11,22,32,38,54)])
  for f in F:verify_matching_cover(E,[list(indices(x)) for x in f])
  pool[name]=(E,F)
 for k in (3,4,5,6):
  U={};Z={};total=restricted=left=0
  for name,(E,F) in pool.items():
   # Take a path with k−2 vertices, each next vertex the least eligible.
   path=[0]
   for _ in range(k-3):
    path.append(min(v for e in E if path[-1] in e for v in e if v not in path))
   part=open94(E,path)
   Y=set();bad=0
   for f in F:
    S,n=profile94(E,part,f);Y.update(S);bad+=n
   U[name]=sorted(Y)
   pool2=set()
   for j in range(4):
    pool2.update(expand94(E,part,F[j%len(F)],9400+100*k+j,80))
   for f in sorted(pool2):
    pole_valid94(E,part,f)
    Y.update(profile94(E,part,f)[0])
   Z[name]=sorted(Y)
   print('POLE',k,name,path,'base profiles',len(U[name]),'expanded profiles',len(Y),'blocked open slices',bad,'/',20*len(F),flush=True)
  for a,b in itertools.combinations_with_replacement(names,2):
   X=set(U[a]);Y=U[b]
   miss=[p for p in itertools.permutations(range(k)) if not joined94(X,Y,p)]
   X=set(Z[a]);Y=Z[b]
   rest=[p for p in miss if not joined94(X,Y,p)]
   total+=len(list(itertools.permutations(range(k))));restricted+=len(miss);left+=len(rest)
   for p in rest:
    # No extension from bounded templates. Solve actual graph afresh.
    assert a==b=='Petersen' and k==6
    E=pool[a][0];K,I,D=open94(E,[0,1,2,3])
    V={v:i for i,v in enumerate(sorted(K))}
    tips=[V[next(v for v in E[e] if v in K)] for e in D]
    F=norm([(V[E[e][0]]+u,V[E[e][1]]+u) for u in (0,len(K)) for e in I]+
           [(tips[j],len(K)+tips[p[j]]) for j in range(k)])
    P=pm_list(F)
    assert bridgeless(F)
    for R in covers(F,P)[0]:
     f=[P[i] for i in R]
     if profile(F,f)[0]:
      verify_matching_cover(F,[list(indices(t)) for t in f]);break
    else:raise AssertionError(('no ASC',F))
  print('ALL WIRINGS',k,total,'initial misses',restricted,'rescued by direct BF search',left,flush=True)
# Tait obstruction on deleted-edge poles.
def uncolourable_pole(E,e):
 n=1+max(map(max,E));u,v=E[e]
 F=[f for f in E if not set(f)&{u,v}];A=[[] for _ in range(n)]
 for i,(a,b) in enumerate(F):A[a].append(i);A[b].append(i)
 used=[0]*n;todo=set(range(len(F)));nodes=0
 def rec():
  nonlocal nodes
  nodes+=1
  if not todo:return True
  i=min(todo,key=lambda i:((7^(used[F[i][0]]|used[F[i][1]])).bit_count(),i))
  a,b=F[i];D=7^(used[a]|used[b])
  todo.remove(i)
  for c in (1,2,4):
   if not D&c:continue
   used[a]|=c;used[b]|=c
   if rec():todo.add(i);used[a]^=c;used[b]^=c;return True
   used[a]^=c;used[b]^=c
  todo.add(i);return False
 return not rec(),nodes

def rand_switch94(E,C,rng):
 C=[set(c) for c in C];a,b=rng.sample(range(6),2);d=C[a]^C[b]
 if not d:return [sorted(c) for c in C]
 inc=collections.defaultdict(list)
 for e in d:
  for v in E[e]:inc[v].append(e)
 R={rng.choice(sorted(d))};Q=list(R)
 while Q:
  i=Q.pop()
  for v in E[i]:
   for j in inc[v]:
    if j not in R:R.add(j);Q.append(j)
 C[a]^=R;C[b]^=R
 return [sorted(c) for c in C]

def odd94():
 for name,g in SOURCE_G6['pm5'].items():
  E=decode_g6(g);C=CERTIFICATES[name,1+max(map(max,E))][0][2]
  found=[]
  for e in range(len(E)):
   z,k=uncolourable_pole(E,e)
   if z:found.append((e,k));break
  print('UNCOLOURABLE POLE SEARCH',name,found,flush=True)
  assert found
  edge=found[0][0]
  g=windmill([(E,C)]*3,(edge,edge,edge))
  assert g is not None
  F,C6=g;verify_matching_cover(F,C6)
  k,good=profile(F,[sum(1<<e for e in c) for c in C6])
  if not good:
   import random
   rng=random.Random(94)
   for i in range(3000):
    C6=rand_switch94(F,C6,rng);k,good=profile(F,[sum(1<<e for e in c) for c in C6])
    if good:break
  assert good
  verify_matching_cover(F,C6)
  print('WINDMILL HIGH ODDNESS',name,1+max(map(max,F)),len(F),'cyclic4',cyclic4_check(F),'index5 by source','oddness>=4 by 3 disjoint uncolourable poles','feasible',k,flush=True)

  if name=='PM5-Fig1-34':
   # Choose connector edge (both endpoints in last ten vertices): deleting it
   # preserves all three vertex-disjoint uncolourable interiors.
   n=1+max(map(max,F));connector=next(i for i,(a,b) in enumerate(F) if a>=n-10 and b>=n-10)
   # Intermediate nested host retains 3+1+1 disjoint uncolourable poles.
   gg=windmill([(F,C6),(E,C),(E,C)],(connector,edge,edge))
   if gg:
    H,D=gg;q,tr=profile(H,[sum(1<<e for e in c) for c in D])
    if not q:
     import random
     rng=random.Random(9405)
     for step in range(3000):
      D=rand_switch94(H,D,rng);q,tr=profile(H,[sum(1<<e for e in c) for c in D])
      if q:break
    if q:
     verify_matching_cover(H,D)
     print('INTERMEDIATE NESTED WINDMILL',1+max(map(max,H)),len(H),'cyclic4',cyclic4_check(H),'index5 by source','oddness>=6 by 5 retained poles','feasible',q,flush=True)
    else:raise AssertionError('walk exhausted without witness')

def more94():
 import random
 rng=random.Random(94266)
 for name in ('PM5-Fig1-46','PM5-Fig1-34'):
  E=norm(decode_g6(SOURCE_G6['pm5'][name]))
  P=pm_list(E);pool=[]
  for R in itertools.islice(covers(E,P)[0],500):
   if profile(E,[P[i] for i in R])[0]:
    pool.append([list(indices(P[i])) for i in R])
  assert uncolourable_pole(E,0)[0]
  for depth in range(2):
   n=max(map(max,E))+1
   choices=[0] if depth==0 else [j for j,(u,v) in enumerate(E) if min(u,v)>=n-10]
   out=[]
   for trial in range(300):
    inp=[(E,rng.sample(rng.choice(pool),6)) for _ in range(3)]
    ec=[rng.choice(choices) for _ in range(3)]
    res=windmill(inp,ec)
    if res is None:continue
    H,C=res;F=[sum(1<<e for e in c) for c in C]
    q,_=profile(H,F)
    if q:
     out.append(C)
     print('Strong windmill',name,depth,trial,ec,len(H),q,flush=True)
     if depth or len(out)>=3:break
   assert out
   print('cyclic4',cyclic4_check(H),'oddness lower',10 if depth else 4,flush=True)
   E=H;pool=out

def five_control94():
 # Protect against conflating oddness, cyclic connectivity, and index.
 check_steffen()
 Z,R=pole()
 E=Z+[(v,25+i) for i,v in enumerate(R)]
 A=[[i for i,e in enumerate(E) if v in e] for v in range(25)]
 def gen(S,t):
  if not S:yield t;return
  for i in A[min(S)]:
   U=set(E[i])&set(range(25))
   if U<=S:yield from gen(S-U,t|1<<i)
 P=list(gen(set(range(25)),0))
 full=(1<<len(E))-1
 # Faster meet-in-the-middle; use an actual matching-row partition on all 6 blocks.
 U={}
 for i,j in combinations(range(len(P)),2):U[P[i]|P[j]]=i,j
 inv=[set() for _ in E]
 for z in U:
  for e in indices(z):inv[e].add(z)
 for x in U:
  rest=sorted(indices(x^full),key=lambda e:len(inv[e]))
  v=set.intersection(*(inv[e] for e in rest))
  if v:
   y=min(v)
   T=U[x]+U[y]
   assert len(set(T))==4
   assert all(all(sum((P[i]>>e)&1 for e in row)==1 for row in A) for i in T)
   assert x|y==full
   print('Z150 four-cover pole masks',tuple(P[i] for i in T),'hence index 4, NOT 5')
   return
 raise AssertionError('no four-cover on pole')


def treelike94():
 # Abreu, Kaiser, Labbate, Mazzuoccolo arXiv:1601.00870 §3.
 # Bit 6 records T, lower six bits record membership of the edge in each row.
 allowed={x for x in range(128) if (x&63).bit_count()==2 and
          ((x&7).bit_count(),x>>6) in {(2,0),(1,0),(1,1),(0,1)}}
 P=norm(DATA['Petersen']['edges'])
 y,z,t=[b for a,b in P if a==0]
 E=[e for e in P if 0 not in e and y not in e]
 for i,b in enumerate(v for e in P if y in e and 0 not in e for v in e if v!=y):
  E.extend([(y,10+i),(10+i,b)])
 E+=[(x,12+j) for j,x in enumerate((10,11,y,z,t))]
 stars=[[i for i,e in enumerate(E) if x in e] for x in range(1,12)]
 assert len(E)==19 and all(len(s)==3 for s in stars)
 def star(a,b,c):return a in allowed and b in allowed and c in allowed and a^b^c==63
 def witness(s):
  def go(D):
   q=[]
   for A in stars:
    U=[i for i in A if i not in D]
    if not U:
     if not star(*(D[i] for i in A)):return
    else:q.append((len(U),U,A))
   if not q:return tuple(D[i] for i in range(19))
   n,U,A=min(q)
   C=[functools.reduce(int.__xor__,(D[i] for i in A if i in D),63)] if n==1 else sorted(allowed)
   for x in C:
    if x in allowed and all(not (D[i]&x&63) for i in A if i in D):
     ans=go(D|{U[0]:x})
     if ans:return ans
  W=go(dict(enumerate(s,14)))
  assert W and W[14:]==s and all(star(*(W[i] for i in A)) for A in stars)
  return W[:14]
 def swap(x):
  return ((x&7)<<3)|((x>>3)&7)|(((x>>6)^((x&7).bit_count()!=1))<<6)
 def perm(x,p):
  return (x&64)|sum(((x>>r)&1)<<i for i,r in enumerate(p))
 perms=list(itertools.permutations(range(3)))
 def orbit(s):
  return {tuple(perm(x,a+tuple(i+3 for i in b)) for x in u)
          for u in (s,tuple(map(swap,s))) for a,b in product(perms,perms)}
 states=[
  ((3, 76, 5, 5, 112),(3, 76, 74, 98, 88), (88, 98, 112, 5, 112)),
  ((3, 76, 5, 112, 5),(3, 76, 74, 98, 88), (88, 98, 112, 112, 5)),
  ((3, 76, 73, 81, 104),(3, 76, 6, 6, 112), (112, 6, 112, 81, 104)),
  ((3, 88, 3, 97, 6),(3, 88, 88, 84, 104), (104, 84, 100, 97, 6)),
  ((3, 88, 88, 76, 112),(3, 88, 3, 98, 5), (5, 98, 100, 76, 112)),
 ]
 U=set().union(*(orbit(s) for s,x,y in states))
 print('TREE edges',E)
 for s,x,y in states:
  assert x in U and y in U and x[3:]==y[:2][::-1]
  assert x[:2]==s[:2] and y[3:]==s[3:] and star(x[2],y[2],s[2])
  print('TREE certificate',s,witness(s))
 # Independently check every labeled state has a decomposition.
 index=collections.defaultdict(set)
 for s in U:index[s[:2]].add(s)
 J=set()
 for x in U:
  for y in index[x[3:][::-1]]:
   m=x[2]^y[2]^63
   if star(x[2],y[2],m):J.add(x[:2]+(m,)+y[3:])
 assert U<=J and states[0][0][::-1] in U
 print('TREE closed alphabet',len(U),'reverse pairs',sum(s[::-1] in U for s in U))

if __name__=='__main__':
 main94()
 networks94()
 polecrucible94()
 odd94()
 more94()
 five_control94()
 treelike94()
 print('REPLAY PASS')
