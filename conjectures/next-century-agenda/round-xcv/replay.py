"""
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
"""
if not __debug__:raise RuntimeError("assertions required")
from pathlib import Path
import sys,hashlib,itertools,collections,random,functools
from itertools import combinations,product
BASE95=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
src95=BASE95/'round-xciv/replay.py'
assert hashlib.sha256(src95.read_bytes()).hexdigest()=='083376fd86862947e517b343f39350786f54e46973f6cfcb51aa21ba2612b312'
old95=sys.argv[:];sys.argv=['prior94',str(BASE95)]
scope95={'__name__':'prior94','__file__':str(src95)}
exec(compile(src95.read_text(),str(src95),'exec'),scope95);sys.argv=old95
globals().update({k:v for k,v in scope95.items() if not k.startswith('__')})

# 0..3: 111 with t=000,110,101,011 as integer masks 0,6,5,3.
# 4..6: 210, seam t includes D0 and the unique D1; identify 0↔2 via half flip.
def normalized95(d,t):
 if d==[1,1,1]:return (0,6,5,3).index(t)
 assert sorted(d)==[0,1,2]
 assert t==sum(1<<i for i,a in enumerate(d) if a!=2)
 return 4+d.index(1)
def incidence95(E):
 n=1+max(map(max,E));A=[[] for _ in range(n)]
 for i,(a,b) in enumerate(E):A[a].append(i);A[b].append(i)
 assert all(len(x)==3 for x in A)
 return A
def fills95(E,T):
 n=1+max(map(max,E));U=(1<<len(E))-1
 A,B,C=T;d0=U^(A|B|C);d1=A^B^C
 adj=[[] for _ in range(n)];dem=[0]*n
 for e in indices(d0):
  a,b=E[e];dem[a]^=1;dem[b]^=1
 for e in indices(d1):
  a,b=E[e];adj[a].append((b,e));adj[b].append((a,e))
 parent=[None]*n;path=[0]*n;order=[];tree=0
 for v in range(n):
  if parent[v] is not None:continue
  parent[v]=(-1,-1);q=[v]
  for a in q:
   order.append(a)
   for b,e in adj[a]:
    if parent[b] is not None:continue
    parent[b]=(a,e);path[b]=path[a]^(1<<e);tree|=1<<e;q.append(b)
 J=d0
 for v in reversed(order):
  if not dem[v]:continue
  a,e=parent[v]
  if a<0:return
  J^=1<<e;dem[a]^=1
 cycles=[(1<<e)^path[E[e][0]]^path[E[e][1]] for e in indices(d1&~tree)]
 return J,cycles,d0,d1
def verify95(E,F,t,J):
 C=[list(indices(x)) for x in F];verify_matching_cover(E,C)
 A=[F[i] for i in t];a,b,c=A;d0=((1<<len(E))-1)^(a|b|c);d1=a^b^c
 assert J&d0==d0 and not J&~(d0|d1)
 assert all(sum((J>>e)&1 for e in row)%2==0 for row in incidence95(E))
def cover_states95(E,F,states,I):
 # complementary triples only; normalized states preserved by half flip.
 m=len(E);n=len(I)
 for tt in combinations(range(1,6),2):
  T=(0,)+tt
  G=fills95(E,[F[i] for i in T])
  if G is None:continue
  J,cycles,d0,d1=G
  for v,row in enumerate(I):
   if len(states[v])==7:continue
   d=[sum(F[i]>>e&1 for i in T) for e in row]
   proj=lambda x:sum((x>>e&1)<<j for j,e in enumerate(row))
   if d!=[1,1,1]:
    z=normalized95(d,proj(J));states[v].setdefault(z,(F,T,J));continue
   H={proj(J):J}
   for c in cycles:
    q=proj(c)
    if q:
     for s,x in list(H.items()):H.setdefault(s^q,x^c)
     if len(H)==4:break
   for s,x in H.items():states[v].setdefault(normalized95(d,s),(F,T,x))
 return all(len(x)==7 for x in states)
def graph_data95():
 G={name:norm(DATA[name]['edges']) for name in ('Petersen','dot2','dot3','flower5','flower7','Loupekine1','Loupekine2','CelminsSwart1','CelminsSwart2','G52a','G52b')}
 for name in ('DoubleStar','Goldberg5'):G[name]=HARD_GRAPHS[name]
 for name,g in SOURCE_G6['pm5'].items():G[name]=decode_g6(g)
 for name,g in list(SOURCE_G6['hog'].items())[2:4]:G[name]=decode_g6(g)
 return G
SATS95={}
def saturation95():
 for name,E in graph_data95().items():
  I=incidence95(E);n=len(I);S=[{} for _ in I];c=0;seen=set();done=False
  def add(C):
   nonlocal c
   F=tuple(sorted(sum(1<<i for i in row) for row in C))
   if F in seen:return False
   seen.add(F);verify_matching_cover(E,[list(indices(x)) for x in F]);c+=1
   return cover_states95(E,F,S,I)
  if (name,n) in CERTIFICATES:
   C=CERTIFICATES[name,n][0][2];done=add(C)
   if not done:
    rng=random.Random(9500+n)
    for k in range(5000):
     C=rand_switch94(E,C,rng)
     if add(C):done=True;break
  exhausted=False
  if not done:
   P=pm_list(E);rows,_=covers(E,P)
   for R in rows:
    if add([list(indices(P[i])) for i in R]):done=True;break
   else:exhausted=True
  for v,Sv in enumerate(S):
   for z,(F,T,J) in Sv.items():
    verify95(E,F,T,J)
    d=[sum(F[i]>>e&1 for i in T) for e in I[v]]
    t=sum((J>>e&1)<<j for j,e in enumerate(I[v]))
    assert normalized95(d,t)==z
  missing=[(v,sorted(set(range(7))-set(s))) for v,s in enumerate(S) if len(s)<7]
  SATS95[name]=(E,S)
  print('SATURATION',name,n,'covers examined',c,'states',sum(map(len,S)),'/',7*n,'missing',missing,'exhaustive',exhausted,flush=True)
  assert not missing
 print('SATURATION FULL',sum(len(Ev[1]) for Ev in SATS95.values()),flush=True)
def align95(E,v,W,F,w,Z,p):
 # p[k] = right port aligned to left port k
 I=incidence95(E)[v];K=incidence95(F)[w]
 R,T,J=W;S,U,L=Z
 R=[R[i] for i in T]+[R[i] for i in range(6) if i not in T]
 S=[S[i] for i in U]+[S[i] for i in range(6) if i not in U]
 def counts(R,I):return [sum(x>>e&1 for x in R[:3]) for e in I]
 d=counts(R,I);e=counts(S,[K[i] for i in p])
 if d!=e:
  assert d==[2-x for x in e]
  A,B,C=S[:3];a0=((1<<len(F))-1)^(A|B|C);a2=(A&B)|(B&C)|(A&C)
  L^=a0|a2;S=S[3:]+S[:3];assert d==counts(S,[K[i] for i in p])
 assert all((J>>I[k]&1)==(L>>K[p[k]]&1) for k in range(3))
 perm={}
 for k in range(3):
  for lo,hi in ((0,3),(3,6)):
   a=[j for j in range(lo,hi) if R[j]>>I[k]&1]
   b=[j for j in range(lo,hi) if S[j]>>K[p[k]]&1]
   assert len(a)==len(b)
   perm.update(zip(a,b))
 assert set(perm)==set(perm.values())==set(range(6))
 S=[S[perm[i]] for i in range(6)]
 assert all((R[r]>>I[k]&1)==(S[r]>>K[p[k]]&1) for k in range(3) for r in range(6))
 return R,J,S,L
def glue95(E,v,W,F,w,Z,p):
 R,J,S,L=align95(E,v,W,F,w,Z,p)
 I=incidence95(E)[v];K=incidence95(F)[w]
 A={x:i for i,x in enumerate(a for a in range(1+max(map(max,E))) if a!=v)}
 B={x:len(A)+i for i,x in enumerate(a for a in range(1+max(map(max,F))) if a!=w)}
 data=[]
 for G,V,X,Y in ((E,A,R,J),(F,B,S,L)):
  for i,(a,b) in enumerate(G):
   if a in V and b in V:data.append((tuple(sorted((V[a],V[b]))),sum((x>>i&1)<<r for r,x in enumerate(X)),Y>>i&1))
 for k,i in enumerate(I):
  a=next(x for x in E[i] if x!=v);b=next(x for x in F[K[p[k]]] if x!=w)
  data.append(((A[a],B[b]),sum((x>>i&1)<<r for r,x in enumerate(R)),J>>i&1))
 data.sort();G=tuple(e for e,x,y in data)
 C=[sum(1<<i for i,(e,x,y) in enumerate(data) if x>>k&1) for k in range(6)]
 Y=sum(1<<i for i,(e,x,y) in enumerate(data) if y)
 verify95(G,C,(0,1,2),Y)
 return G,C,Y
def crosspairs95():
 from itertools import permutations,combinations_with_replacement
 total=realized=0
 # Every vertex pair and every port order: all seven-state support is uniform.
 # Explicit graph realization for the cap-0 pair in each graph-type pair,
 # all six edge permutations and all seven state choices.
 for A,B in combinations_with_replacement(SATS95,2):
  E,U=SATS95[A];F,V=SATS95[B]
  for p in permutations(range(3)):
   permstate={0:0}
   for a,t in enumerate((6,5,3),1):permstate[a]=1+(6,5,3).index(sum((t>>k&1)<<p[k] for k in range(3)))
   for k in range(3):permstate[4+k]=4+p[k]
   for i in range(len(U)):
    for j in range(len(V)):
     assert all(z in U[i] and permstate[z] in V[j] for z in range(7));total+=1
   for z in range(7):glue95(E,0,U[0][z],F,0,V[0][permstate[z]],p);realized+=1
 print('ALL CROSSPAIR NORMALIZED COMPATIBLE',total,'actual representative graph+BF+fill certificates',realized,flush=True)
def four_given95(E,D,maxnodes=5000):
 # D is the proposed doubly-covered PM, all other edges singly covered.
 I=incidence95(E);m=len(E);n=len(I)
 dom=[sum(1<<z for z in range(1,16) if z.bit_count()==(2 if D>>i&1 else 1)) for i in range(m)]
 # Color permutation: fix double edge at vertex 0 to 0011 and fixed order singles to 0100/1000.
 for i in I[0]:dom[i]=1<<(3 if D>>i&1 else 4 if i==min(j for j in I[0] if not D>>j&1) else 8)
 nodes=0
 def dfs(d,Q):
  nonlocal nodes
  nodes+=1
  if nodes>maxnodes:raise TimeoutError
  Q=list(Q)
  while Q:
   v=Q.pop();a,b,c=I[v];aa,bb,cc=d[a],d[b],d[c];x=y=z=0
   for i in indices(aa):
    for j in indices(bb):
     if i&j:continue
     k=15^(i|j)
     if cc>>k&1:x|=1<<i;y|=1<<j;z|=1<<k
   if not x:return None
   for i,t in zip((a,b,c),(x,y,z)):
    if d[i]!=t:d[i]=t;Q.extend(w for w in E[i] if w!=v)
  rem=[i for i in range(m) if d[i].bit_count()>1]
  if not rem:return [a.bit_length()-1 for a in d]
  i=min(rem,key=lambda i:(d[i].bit_count(),-sum(d[j].bit_count()==1 for v in E[i] for j in I[v]),i))
  for x in indices(d[i]):
   dd=d[:];dd[i]=1<<x;r=dfs(dd,E[i])
   if r is not None:return r
  return None
 try:z=dfs(dom,range(n))
 except TimeoutError:return None,-nodes
 if z is None:return None,nodes
 C=[[i for i,x in enumerate(z) if x>>j&1] for j in range(4)]
 unioncover(E,C);return C,nodes
def random_pm95(E,rng):
 I=incidence95(E);n=len(I);todo=set(range(n));M=[]
 def rec():
  if not todo:return True
  v=min(todo,key=lambda v:(sum(next(x for x in E[i] if x!=v) in todo for i in I[v]),v))
  P=[i for i in I[v] if next(x for x in E[i] if x!=v) in todo];rng.shuffle(P)
  for i in P:
   w=next(x for x in E[i] if x!=v);todo.remove(v);todo.remove(w);M.append(i)
   if rec():return True
   M.pop();todo.add(w);todo.add(v)
  return False
 assert rec();return sum(1<<i for i in M)
def steffen95():
 Z,R=pole();E=[];tags=[]
 for s in range(6):
  for i,(a,b) in enumerate(Z):E.append((25*s+a,25*s+b));tags.append(i)
 for j,x in enumerate(R):
  for s in range(3):E.append((25*s+x,25*(3+(s+j)%3)+x));tags.append(34+j)
 pairs=sorted((tuple(sorted(e)),t) for e,t in zip(E,tags));F=tuple(e for e,t in pairs);C=[[i for i,(e,t) in enumerate(pairs) if t in row] for row in ZM]
 verify_matching_cover(F,C);return F,C
def large_index95(name,E,C):
 rng=random.Random(9561+len(E));seen=set();total=0;capped=0
 for j in range(1200):
  D=sum(1<<i for i in C[j]) if j<6 else random_pm95(E,rng)
  if D in seen:continue
  seen.add(D);z,k=four_given95(E,D);total+=abs(k);capped+=k<0
  if z:
   print('INDEX4 LARGE POSITIVE',name,'PM trial',j,'nodes',total,'cap',capped,'four PMs',z,flush=True);return z
 print('INDEX4 LARGE UNRESOLVED',name,len(seen),'nodes',total,'caps',capped,flush=True)
 return None
def prior_asc95(name,E):
 n=1+max(map(max,E));tag,T,C,z=CERTIFICATES[(name,n)][0]
 F=tuple(sum(1<<i for i in row) for row in C);J=sum((x.bit_count()%2)<<i for i,x in enumerate(z))
 verify95(E,F,T,J)
 return profile(E,F)[0]
def index_stress95():
 for name,E in [('G52a',G52(False)),('G52b',G52(True))]+[(name,decode_g6(g)) for name,g in SOURCE_G6['odd44'].items()]+[(name,decode_g6(g)) for name,g in list(SOURCE_G6['hog'].items())[2:4]]+[(name,norm(DATA[name]['edges'])) for name in ('CelminsSwart1','CelminsSwart2','Loupekine1','Loupekine2')]+[('Goldberg5',HARD_GRAPHS['Goldberg5'])]:
  # Exact 4-cover decision on all PMs of finite graph.
  q,k,p=at_most_four(E)
  assert q is not None;unioncover(E,[list(indices(x)) for x in q])
  print('INDEX4 EXACT',name,'PMs',p,'<=4',q is not None,'nodes',k,'ASC exact seam',prior_asc95(name,E),flush=True)
 for name in ('putman-112-main','putman-112-d3'):
  a=ARCHIVE[name];E=norm(a['edges']);C=CERTIFICATES[name,112][0][2];assert large_index95(name,E,C);print('ASC exact seam',name,prior_asc95(name,E),flush=True)
 E,C=steffen95();assert large_index95('Z150',E,C);F=tuple(sum(1<<i for i in row) for row in C);assert profile(E,F)[0]>0;print('ASC Z150 exact fill',profile(E,F)[0],flush=True)


def lukotka95():
 # arXiv:1311.0512, p.20. Distinct copies even for adjacent replacements.
 P,S=SATS95['Petersen'];K=incidence95(P)[0]
 def bits(F,J,i):return sum((x>>i&1)<<r for r,x in enumerate(F))|((J>>i&1)<<6)
 def certify(data,n):
  assert len(data)*2==3*n and set(x for e,_ in data for x in e)==set(range(n))
  E=[tuple(sorted(e)) for e,t in data]
  assert len(set(E))==len(E) and all(x!=y for x,y in E)
  A=[sum(((t>>r)&1)<<i for i,(_,t) in enumerate(data)) for r in range(7)]
  verify95(E,A[:6],(0,1,2),A[6])
  return hashlib.sha256(repr(data).encode()).hexdigest()
 for name in ('Petersen','dot2','CelminsSwart1','PM5-Fig1-46','G52a','G52b'):
  E,U=SATS95[name];I=incidence95(E)
  W=U[0][0];F,T,J=W
  A=[F[i] for i in T]+[F[i] for i in range(6) if i not in T]
  for stride in (0,1,2):
   D=[];ends=[[] for e in E]
   for v,row in enumerate(I):
    d=[sum(F[i]>>e&1 for i in T) for e in row]
    p=[(j+stride*v)%3 for j in range(3)]
    t=sum((J>>e&1)<<p[j] for j,e in enumerate(row))
    z=normalized95([d[p.index(j)] for j in range(3)],t)
    R,Q,B,L=align95(E,v,W,P,0,S[0][z],p)
    assert R==A and J==Q
    for i,(a,b) in enumerate(P):
     if i not in K:D.append(((9*v+a-1,9*v+b-1),bits(B,L,i)))
    for j,e in enumerate(row):
     u=next(x for x in P[K[p[j]]] if x)
     ends[e].append(9*v+u-1)
   D.extend((tuple(pair),bits(A,J,i)) for i,pair in enumerate(ends))
   print('LUKOTKA P3',name,9*len(I),stride,certify(D,9*len(I)))
 for k in (1,2,5,10,17):
  D=[]
  for j,e in enumerate(K):
   R,Q,B,L=align95(P,0,S[0][0],P,0,S[0][0],[(i-j)%3 for i in range(3)])
   prev=0
   for r in range(k):
    base=2+10*(j*k+r)
    a,b=P[K[0]]
    if (r+j)%2:a,b=b,a
    D.append(((prev,base+a),bits(R,Q,e)));prev=base+b
    for i,(x,y) in enumerate(P):
     if i!=K[0]:D.append(((base+x,base+y),bits(B,L,i)))
   D.append(((prev,1),bits(R,Q,e)))
  print('LUKOTKA P1 theta',k,30*k+2,certify(D,30*k+2))
def terminal_walk95(E,part,F,seed,steps):
 # Force a two-row exchange through a loose edge; alternate with ordinary switches.
 K,I,D=part
 rng=random.Random(seed)
 inc={v:[i for i,e in enumerate(E) if v in e] for v in K}
 U=sum(1<<i for i in I+D)
 rows=[f&U for f in F]
 for t in range(steps):
  if t%4:
   e=rng.choice(D)
   i=rng.choice([i for i,r in enumerate(rows) if r>>e&1])
   j=rng.choice([j for j,r in enumerate(rows) if not r>>e&1])
  else:
   i,j=rng.sample(range(6),2)
   if rows[i]==rows[j]:continue
   e=rng.choice(list(indices(rows[i]^rows[j])))
  diff=rows[i]^rows[j]
  Q=[e];R=1<<e
  for e in Q:
   for v in E[e]:
    if v in K:
     for p in inc[v]:
      if (diff&~R)>>p&1:R|=1<<p;Q.append(p)
  rows[i]^=R;rows[j]^=R
  yield tuple(sorted(rows))
# Complete open-pole signatures: enumerate actual matchings of the kept vertices,
# with each semiedge covering its kept endpoint only. No requirement that a
# matching on the open pole extend through its removed cap.
def pole95_matchings(E,part):
 K,I,D=part
 active=sorted(I+D)
 A={v:[] for v in K}
 for i,e in enumerate(active):
  s=sum(1<<v for v in E[e] if v in K)
  for v in indices(s):A[v].append((s,i))
 def draw(U,M):
  if not U:yield M;return
  v=min(indices(U),key=lambda v:sum(s&U==s for s,i in A[v]))
  for s,i in A[v]:
   if s&U==s:yield from draw(U^s,M|(1<<i))
 P=sorted(draw(sum(1<<v for v in K),0))
 assert len(P)==len(set(P))
 return active,P

def pole95_profile(E,part,limit=None):
 active,P=pole95_matchings(E,part)
 # Frozen deficit enumerator uses only compressed edge count, not endpoints.
 # Its complete search also applies to open matchings of variable edge count:
 # every kept vertex receives one incidence per row, six rows total.
 # In particular a completed double cover cannot have <6 rows.
 rows,stats=covers([E[e] for e in active],P)
 mapped=[sum(1<<active[i] for i in indices(r)) for r in P]
 seen=set();U=set();bad=0
 for R in rows:
  assert R not in seen;seen.add(R)
  F=tuple(mapped[i] for i in R)
  pole_valid94(E,part,F)
  X,b=profile94(E,part,F);U.update(X);bad+=b
  if limit is not None and len(seen)>=limit:return U,len(P),len(seen),bad,False
 return U,len(P),len(seen),bad,True

@functools.lru_cache(None)
def pole95_universe(k):
 # Unrestricted boundary alphabet from row parity, twice-per-port
 # multiplicity, and the D0/D2 forcing rule for an even fill boundary.
 B=[x for x in range(1<<k) if x.bit_count()%2==k%2]
 U=set();Q=collections.defaultdict(list)
 for T in itertools.combinations_with_replacement(B,3):
  counts=tuple(sum((a>>j)&1 for a in T) for j in range(k))
  if max(counts)<=2:Q[counts].append(T)
 for C,Ts in Q.items():
  other=tuple(2-c for c in C)
  for T in Ts:
   for W in Q.get(other,()):
    d0=sum(1<<j for j,c in enumerate(C) if c==0)
    d1=sum(1<<j for j,c in enumerate(C) if c==1)
    q=d1
    while True:
     J=d0|q
     if J.bit_count()%2==0:U.add((*T,*W,J))
     if not q:break
     q=(q-1)&d1
 return U

def z150_net95():
 Z,R=pole();E=[];tag=[]
 for s in range(6):
  for i,(a,b) in enumerate(Z):E.append((25*s+a,25*s+b));tag.append(i)
 for j,x in enumerate(R):
  for s in range(3):
   E.append((25*s+x,25*(3+(s+j)%3)+x));tag.append(34+j)
 order=sorted(range(len(E)),key=lambda i:tuple(sorted(E[i])))
 F=[tuple(sorted(E[i])) for i in order];C=[[k for k,i in enumerate(order) if tag[i] in row] for row in ZM]
 verify_matching_cover(F,C);assert profile(F,[sum(1<<e for e in r) for r in C])[0]
 return F,C

def pole95_edges(name):
 if name=='Z150':return z150_net95()[0]
 if name in ('putman-112-main','putman-112-d3','hog-57280-68'):
  import ast
  raw=(BASE95/'round-lxxxiii/six-gate-audit.md').read_bytes()
  assert hashlib.sha256(raw).hexdigest()=='1150837543f5541b505f274b4d4a38289bc9ec5c3ad35c79b44d6e00827c17b9'
  archive=ast.literal_eval(next(l[8:] for l in raw.decode().splitlines() if l.startswith('ARCHIVE=')))
  return norm(archive[name]['edges'])
 if name in DATA:return norm(DATA[name]['edges'])
 if name.startswith('flower'):return flower(int(name[6:]))
 for group in SOURCE_G6.values():
  if name in group:return norm(decode_g6(group[name]))
 if name in globals() and isinstance(globals()[name],(tuple,list)):return norm(globals()[name])
 raise KeyError(name)

def pole95_open(E,k):
 # A connected induced path leaves exactly k exposed semiedges.
 path=[0]
 while len(path)<k-2:
  cand=[y for e in E if path[-1] in e for y in e if y not in path and
    sum(1 for uv in E if y in uv and any(x in uv for x in path))==1]
  assert cand,(path,k)
  path.append(min(cand))
 return path,open94(E,path)

def pole_rigidity95():
 names=['Petersen','dot2','dot3','Loupekine1','Loupekine2','CelminsSwart1','CelminsSwart2']
 pool={}
 for k in (4,5):
  alphabet=pole95_universe(k)
  assert len(alphabet)=={4:262,5:3870}[k]
  print('POLE ALPHABET',k,len(alphabet),flush=True)
  for name in names:
   E=pole95_edges(name);path,part=pole95_open(E,k)
   # The small poles are exhaustive; the larger instances have explicit
   # deterministic budgets. The flag records actual exhaustion.
   lim=None if name=='Petersen' else 20000
   U,p,c,b,full=pole95_profile(E,part,lim)
   assert U<=alphabet
   expected={4:[(11,9,138),(31,113,242),(32,116,246),(54,588,262),(54,592,262),(88,2414,244),(94,2510,256)],
             5:[(14,26,1254),(39,375,2290),(38,340,2238),(78,2787,3488),(75,2594,3764),(108,5830,3254),(123,8207,3754)]}
   assert full and (p,c,len(U))==expected[k][names.index(name)],(name,k,p,c,len(U),full)
   pool[name,k]=U
   print('OPEN POLE',name,k,path,'PM',p,'covers',c,'profile',len(U),'missing',len(alphabet-U),
      'blocked slices',b,'EXHAUSTIVE' if full else 'PREFIX ONLY',flush=True)
  # Exact graph-wide no-overlap is asserted only if both entire open-pole
  # enumerations exhausted. Positive intersections need only a witness.
  for (a,ka),(b,kb) in itertools.combinations_with_replacement(sorted(pool),2):
   if ka!=k or kb!=k:continue
   X,Y=pool[a,k],pool[b,k]
   miss=[p for p in itertools.permutations(range(k)) if not joined94(X,Y,p)]
   assert not miss
   print('EXHAUSTIVE OPEN JOIN',k,a,b,'blocked wirings',len(miss),'/',__import__('math').factorial(k),flush=True)
 return pool

def net95_cover(name,E):
 if name=='Z150':return z150_net95()[1]
 n=1+max(map(max,E));item=CERTIFICATES.get((name,n))
 if item is not None:
  assert item[0] is not None
  C=item[0][2]
  verify_matching_cover(E,C)
  return C
 if name.startswith('flower'):
  # Construct a source cover by the standard complete matching recursion,
  # only when the frozen source catalogue lacks it; explicit finite bound
  # on candidate covers, not an exhaustive negative result.
  P=pm_list(E)
  for R in itertools.islice(covers(E,P)[0],512):
   if profile(E,[P[i] for i in R])[0]:
    C=[list(indices(P[i])) for i in R];verify_matching_cover(E,C);return C
  return None
 # For supplemental graph-wide state witnesses, use one exact cover already
 # certified by the saturation stage, if available.
 if name in SATS95:
  _,sv=SATS95[name]
  for d in sv:
   for F,T,J in d.values():
    C=[list(indices(x)) for x in F];verify_matching_cover(E,C);return C
 return None

def net95_block(name,kinds,C=None):
 E=pole95_edges(name)
 M=net95_cover(name,E) if C is None else C
 if M is None:return None
 n=1+max(map(max,E));used=set();removed=set();caps=[];ce=[];ends=[]
 for kind in kinds:
  if kind==2:
   candidates=[(e,{e}) for e in range(len(E))]
  else:
   candidates=[(v,{e for e,uv in enumerate(E) if v in uv}) for v in range(n)]
  for idx,t in candidates:
   if used&t or any(removed.intersection(E[e]) for e in t):continue
   used|=t;caps.append((kind,idx))
   if kind==2:ce.append((idx,));ends.append(tuple(E[idx]))
   else:
    removed.add(idx);ss=tuple(sorted(t));ce.append(ss)
    ends.append(tuple(next(v for v in E[e] if v!=idx) for e in ss))
   break
  else:raise AssertionError((name,kinds,caps))
 assert all(not removed.intersection(vs) for vs in ends)
 return E,M,caps,ce,ends

NET95_LAST_CERT=None
def net95_fixed_join(blocks,links,cover_cap=10000,pools=None,profile_override=None):
 global NET95_LAST_CERT
 NET95_LAST_CERT=None
 # Every profile is exhaustively projected for a fixed unordered cover,
 # including all 720 row permutations. A cutoff in the CSP search is
 # separately reported as CAPPED, never UNSAT.
 topology,nv=net94_topology(blocks,links)
 profiles=profile_override
 if profiles is None:
  profiles=[]
  for i,(E,M,caps,ce,ends) in enumerate(blocks):
   U={}
   for C in ([M] if pools is None else pools[i]):
    U.update(net94_profiles(E,C,ce))
   profiles.append(U)
 offsets=[[sum(map(len,ce[:i])) for i in range(len(ce))] for E,M,caps,ce,ends in blocks]
 def sub(b,c,k):
  return k[offsets[b][c]:offsets[b][c]+len(blocks[b][3][c])]
 tables=[]
 for a,i,b,j,p in links:
  left={k:sub(a,i,k) for k in profiles[a]}
  right={k:sub(b,j,k) for k in profiles[b]}
  if len(blocks[a][3][i])==3:right={k:tuple(s[p[x]] for x in range(3)) for k,s in right.items()}
  tables.append((a,b,left,right))
 pairwise=[bool(set(L.values())&set(R.values())) for a,b,L,R in tables]
 def propagate(D):
  change=True
  while change:
   change=False
   for a,b,L,R in tables:
    common={L[k] for k in D[a]}&{R[k] for k in D[b]}
    if not common:return None
    A={k for k in D[a] if L[k] in common};B={k for k in D[b] if R[k] in common}
    if len(A)<len(D[a]):D[a]=A;change=True
    if len(B)<len(D[b]):D[b]=B;change=True
  return D
 nodes=0;capped=False
 def search(D):
  nonlocal nodes,capped
  nodes+=1
  if nodes>cover_cap:capped=True;return None
  D=propagate(D)
  if D is None or any(not d for d in D):return None
  ii=[i for i,d in enumerate(D) if len(d)>1]
  if not ii:return [next(iter(d)) for d in D]
  i=min(ii,key=lambda i:len(D[i]))
  for k in sorted(D[i]):
   Z=D.copy();Z[i]={k}
   ans=search(Z)
   if ans is not None:return ans
   if capped:return None
  return None
 W=search([set(P) for P in profiles])
 status='CAPPED' if capped else ('UNSAT POOL' if pools is not None or profile_override is not None else 'UNSAT FIXED') if W is None else 'PASS'
 if W is not None:
  # Reconstruct the exact six row masks and J on the actual topology,
  # preserving all original and sewn edge occurrences in the same order.
  masks=[];js=[]
  for i,(E,M,caps,ce,ends) in enumerate(blocks):
   rows,J=profiles[i][W[i]]
   deleted={e for cap in ce for e in cap}
   for e in range(len(E)):
    if e not in deleted:masks.append(sum(((r>>e)&1)<<k for k,r in enumerate(rows)));js.append((J>>e)&1)
  for a,i,b,j,p in links:
   L=sub(a,i,W[a]);R=sub(b,j,W[b])
   if len(L)==1:
    assert L==R
    masks.extend([L[0][0]]*2);js.extend([L[0][1]]*2)
   else:
    assert all(L[x]==R[p[x]] for x in range(3))
    masks.extend([m for m,jj in L]);js.extend([jj for m,jj in L])
  assert len(masks)==len(js)==len(topology)
  M=[[e for e,m in enumerate(masks) if (m>>j)&1] for j in range(6)]
  F=[sum(1<<e for e in row) for row in M];J=sum(j<<e for e,j in enumerate(js))
  verify_matching_cover(topology,M)
  verify95(topology,F,(0,1,2),J)
  assert parity(topology,F[:3])
  NET95_LAST_CERT=tuple(m|(j<<6) for m,j in zip(masks,js))
 return status,nv,len(topology),tuple(map(len,profiles)),nodes,pairwise

def net95_skeleton(names,shape,kind,reverse=False,override=None):
 n=len(names)
 if shape=='ring':edges=[(i,(i+1)%n) for i in range(n)]
 elif shape=='chain':edges=[(i,i+1) for i in range(n-1)]
 elif shape=='branch':edges=[((i-1)//2,i) for i in range(1,n)]
 else:raise ValueError(shape)
 degree=[0]*n;links=[]
 for a,b in edges:
  p=tuple(range(kind))
  if reverse:p=p[::-1]
  links.append((a,degree[a],b,degree[b],p));degree[a]+=1;degree[b]+=1
 blocks=[net95_block(name,[kind]*d,None if override is None else override.get(i)) for i,(name,d) in enumerate(zip(names,degree))]
 assert all(b is not None for b in blocks),names
 return blocks,links

def net95_oddness(E):
 P=pm_list(E);n=1+max(map(max,E));U=(1<<len(E))-1
 assert P
 def odd(M):
  adj=[[] for _ in range(n)]
  for e in indices(U^M):
   a,b=E[e];adj[a].append(b);adj[b].append(a)
  assert all(len(xs)==2 for xs in adj)
  seen=set();o=0
  for v in range(n):
   if v in seen:continue
   seen.add(v);q=[v]
   for a in q:
    for b in adj[a]:
     if b not in seen:seen.add(b);q.append(b)
   o+=len(q)%2
  return o
 return min(map(odd,P)),len(P)

def large_poles95(small):
 pool=dict(small);cnt={4:0,5:0};bad={4:0,5:0}
 H='Generated_graphs.38.06.sn.cyc4.g6#1'
 for name in ('PM5-Fig1-34','PM5-Fig1-46','Goldberg5',H,'G52a','G52b',
              'putman-112-main','putman-112-d3','Z150'):
  E=pole95_edges(name);C=net95_cover(name,E)
  rng=__import__('random').Random(9550+len(E))
  Flist=[]
  for j in range(24):
   verify_matching_cover(E,C)
   Flist.append(tuple(sum(1<<e for e in r) for r in C));C=rand_switch94(E,C,rng)
  for k in (4,5):
   path,part=pole95_open(E,k);U=set()
   for F in Flist:U.update(profile94(E,part,F)[0])
   V=set(U)
   for j in range(4):
    for F in expand94(E,part,Flist[j],9570+len(E)+j+100*k,32):
     pole_valid94(E,part,F);V.update(profile94(E,part,F)[0])
   if k==5:
    for j in range(4):
     for F in terminal_walk95(E,part,Flist[5*j],9530+len(E)+j+100*k,192 if name.startswith('putman') else 96):
      pole_valid94(E,part,F);V.update(profile94(E,part,F)[0])
   assert V<=pole95_universe(k)
   pool[name,k]=V
   print('LARGE OPEN POLE',name,k,path,len(U),len(V),'of',len(pole95_universe(k)),
         'BOUNDED covers/switch walks only',flush=True)

  # Missing keys are inconclusive, positive joins are conclusive.
  for k in (4,5):
   X=pool[name,k]
   for (other,j),Y in list(pool.items()):
    if j!=k:continue
    misses=[p for p in itertools.permutations(range(k)) if not joined94(X,Y,p)]
    cnt[k]+=24 if k==4 else 120
    if misses:print('POOL GAP',name,other,k,len(misses),misses[:2],flush=True)
    bad[k]+=len(misses)
 assert cnt=={4:2592,5:12960} and bad=={4:0,5:0}
 print('EXTENDED POLE JOINS',cnt,bad,flush=True)

def cyclic5_screen95(E):
 n=1+max(map(max,E));A=[[] for _ in range(n)];B=[0]*n;S=[1<<v for v in range(n)]
 for i,(a,b) in enumerate(E):
  A[a].append(b);A[b].append(a);B[a]^=1<<i;B[b]^=1<<i
 parent={0:None};Q=[0]
 for v in Q:
  for w in A[v]:
   if w not in parent:parent[w]=v;Q.append(w)
 assert len(Q)==n
 for v in reversed(Q[1:]):B[parent[v]]^=B[v];S[parent[v]]^=S[v]
 U=(1<<n)-1
 def hascycle(T):
  par={v:v for v in indices(T)}
  def root(v):
   while par[v]!=v:v=par[v]
   return v
  for a,b in E:
   if ((T>>a)&1) and ((T>>b)&1):
    a,b=root(a),root(b)
    if a==b:return True
    par[a]=b
  return False
 cnt=0
 # Any cut of size <=4 crosses <=4 edges of this spanning tree. Its
 # shore is the symmetric difference of those rooted fundamental shores.
 for k in range(1,5):
  for C in combinations(range(1,n),k):
   F=0
   for j in C:F^=B[j]
   if F.bit_count()>4:continue
   T=0
   for j in C:T^=S[j]
   # Independent endpoint recomputation for candidate small cuts.
   assert F==sum(1<<e for e,(a,b) in enumerate(E) if ((T>>a)^(T>>b))&1)
   cnt+=1
   if hascycle(T) and hascycle(U^T):return False,cnt,F.bit_count(),tuple(indices(T))
 return True,cnt,None,None

def cyclic5_controls95():
 H='Generated_graphs.38.06.sn.cyc4.g6#1'
 h28='Generated_graphs.28.06.sn.cyc4.g6#1'
 for name in ('flower5','flower7','flower9','flower11','flower13','SzekeresInitial','Watkins','CelminsSwart1','CelminsSwart2','DoubleStar',H,h28):
  E=pole95_edges(name);z=cyclic5_screen95(E)
  assert z[0]==(name.startswith('flower') or name in ('DoubleStar',h28))
  F=tuple(sum(1<<i for i in row) for row in net95_cover(name,E))
  passes=0
  for T in combinations(range(6),3):
   test=fills95(E,[F[i] for i in T])
   if test is not None:
    verify95(E,F,T,test[0]);passes+=1
  assert passes>0
  print('CYCLIC5 EXACT',name,z,'fixed BF passing triples',passes,flush=True)
 E=pole95_edges(h28);adj=[[] for _ in range(1+max(map(max,E)))]
 for i,(a,b) in enumerate(E):adj[a].append((b,i));adj[b].append((a,i))
 shortest=len(E)+1
 for i,(a,b) in enumerate(E):
  D={a:0};q=[a]
  for x in q:
   for y,e in adj[x]:
    if e!=i and y not in D:D[y]=D[x]+1;q.append(y)
  if b in D:shortest=min(shortest,D[b]+1)
 assert shortest>=6
 print('CYCLIC5 GIRTH exact',h28,shortest,flush=True)

def networks95():
 small=pole_rigidity95()
 cyclic5_controls95()
 large_poles95(small)
 H='Generated_graphs.38.06.sn.cyc4.g6#1'
 cases=[
  ('chain',3,['CelminsSwart1','CelminsSwart2','PM5-Fig1-46']),
  ('ring',3,['PM5-Fig1-34','PM5-Fig1-46','Goldberg5',H]),
  ('branch',3,['G52a','G52b','CelminsSwart1','CelminsSwart2','SzekeresInitial','Watkins']),
  ('ring',3,['putman-112-main','putman-112-d3','G52a','G52b','PM5-Fig1-34','PM5-Fig1-46','Goldberg5',H]),
  ('chain',2,['odd44-1','odd44-2','odd44-3','odd44-4','odd44-5','odd44-6']),
  ('ring',2,['flower5','flower7','flower9','flower11','flower13','Watkins','DoubleStar','Goldberg5']),
  ('branch',2,['putman-112-main','putman-112-d3','SzekeresInitial','DoubleStar','PM5-Fig1-46','PM5-Fig1-34','G52a','G52b']),
  ('chain',2,['Z150','Z150','putman-112-main','putman-112-d3']),
  ('ring',3,['Z150','Z150','putman-112-main','putman-112-d3'])
 ]
 # Explicit oddness min for the six input blocks; across a tree 2-sum every
 # global matching restricts to capped local matchings (cross 0 or 2 cut
 # edges). At most two odd cycles disappear per sewn interface. This is a
 # certified lower bound for the chain, not an unsupported claim for rings.
 odd=[net95_oddness(pole95_edges(x)) for x in cases[4][2]]
 lower=sum(x[0] for x in odd)-2*(len(odd)-1)
 print('ODDNESS 2SUM TREE bound',lower,'exact input minima and PM counts',odd,flush=True)
 assert lower>=4
 counts=collections.Counter()
 expected=['UP','UU','UU','UU','PP','PP','PP','PP','UU']
 for case_idx,(shape,kind,names) in enumerate(cases):
  for reverse in (False,True):
   blocks,links=net95_skeleton(names,shape,kind,reverse)
   z=net95_fixed_join(blocks,links)
   assert z[0]=={'U':'UNSAT FIXED','P':'PASS'}[expected[case_idx][int(reverse)]]
   counts[z[0]]+=1
   print('NETWORK95',shape,kind,'reversed' if reverse else 'identity',names,z,flush=True)
   if z[0]=='UNSAT FIXED':
    # Perturb simultaneously, one Kempe-switch chain per complete block,
    # and retry the entire common-label network; all trials are bounded.
    rng=__import__('random').Random(9501+len(names)+kind)
    pools=[[b[1]] for b in blocks]
    for trial in range(24):
     BB=[]
     for i,(E,M,caps,ce,ends) in enumerate(blocks):
      M=rand_switch94(E,M,rng)
      verify_matching_cover(E,M)
      BB.append((E,M,caps,ce,ends))
      pools[i].append(M)
     q=net95_fixed_join(BB,links)
     blocks=BB
     if q[0]=='PASS':
      counts['same graph repair']+=1
      print('NETWORK95 RESCUED cover perturbation',shape,kind,trial+1,q,flush=True);break
    else:
     # Combine independently chosen *whole block* covers from each trial;
     # every port of that block still has a single common row permutation.
     pool_answer=net95_fixed_join(blocks,links,pools=pools)
     print('NETWORK95 COVER POOL',shape,kind,25,pool_answer,flush=True)
     if pool_answer[0]=='PASS':counts['same graph repair']+=1;continue
     print('NETWORK95 PERTURBATION BUDGET only',shape,kind,24,flush=True)
     for retry in range(8):
      LL=[(a,i,b,j,tuple(rng.sample(list(p),len(p)))) for a,i,b,j,p in links]
      w=net95_fixed_join(blocks,LL,pools=pools)
      if w[0]=='PASS':
       counts['rewired graph repair']+=1
       print('NETWORK95 RESCUED seam rewiring after cover walk',shape,kind,retry+1,w,flush=True);break
     else:print('NETWORK95 REWIRE BUDGET only',shape,kind,8,flush=True)
 print('NETWORK95 TOTAL',dict(counts),flush=True)
 assert counts=={'UNSAT FIXED':9,'PASS':9,'same graph repair':4,'rewired graph repair':5}
 strong_original95()
def open95_fills(E,part,F,ports):
 K,I,D=part
 A,B,C=F;U=sum(1<<e for e in I+D);d0=U^(A|B|C);d1=A^B^C
 assert not A&B&C
 demand={v:0 for v in K}
 J0=d0
 for e in indices(d0):
  for v in E[e]:
   if v in K:demand[v]^=1
 adj={v:[] for v in K}
 for e in I:
  if (d1>>e)&1:
   a,b=E[e];adj[a].append((b,e));adj[b].append((a,e))
 parent={};order=[]
 for v in sorted(K):
  if v in parent:continue
  parent[v]=None;q=[v]
  for a in q:
   order.append(a)
   for b,e in adj[a]:
    if b not in parent:parent[b]=(a,e);q.append(b)
 free=[e for e in D if (d1>>e)&1];out={}
 for x in range(1<<len(free)):
  dem=demand.copy();J=J0
  for i,e in enumerate(free):
   if (x>>i)&1:
    J|=1<<e
    v=next(v for v in E[e] if v in K);dem[v]^=1
  for v in reversed(order):
   if dem[v] and parent[v] is not None:
    a,e=parent[v];J|=1<<e;dem[a]^=1;dem[v]=0
  if any(dem.values()):continue
  assert all(sum((J>>e)&1 for e in I+D if v in E[e])%2==0 for v in K)
  out[tuple((J>>e)&1 for e in ports)]=J
 return out

def open95_profiles(E,part,F,ports):
 pole_valid94(E,part,F)
 fill={t:open95_fills(E,part,[F[i] for i in t],ports) for t in combinations(range(6),3)}
 out={}
 for p in itertools.permutations(range(6)):
  R=[F[i] for i in p];T=tuple(sorted(p[:3]))
  m=[sum(((r>>e)&1)<<i for i,r in enumerate(R)) for e in ports]
  for x,J in fill[T].items():out.setdefault(tuple(zip(m,x)),(R,J))
 return out

def net95_open_repair(blocks,links,budget=64,seed=951934):
 # Open-pole repair differs from capped covers: in a ring the seams are
 # not individual cuts, so demanding cap extendibility can lose witnesses.
 # Every sampled partial row cover is checked on all surviving vertices.
 profiles=[];parts=[];walks=[]
 for bi,(E,M,caps,ce,ends) in enumerate(blocks):
  assert all(kind==3 for kind,_ in caps)
  K=set(range(1+max(map(max,E))))-{v for _,v in caps}
  I=[e for e,(a,b) in enumerate(E) if a in K and b in K]
  D=[e for cap in ce for e in cap];part=(K,I,D)
  assert set(D)=={e for e,(a,b) in enumerate(E) if (a in K)^(b in K)}
  F=[sum(1<<e for e in r) for r in M]
  U=sum(1<<e for e in I+D);F=tuple(x&U for x in F)
  profiles.append(open95_profiles(E,part,F,D));parts.append(part)
  walks.append(iter(expand94(E,part,F,seed+bi,budget)))
 seen=[set() for b in blocks]
 for steps in (8,16,32,64,128,256):
  if steps>budget:break
  for i,(E,M,caps,ce,ends) in enumerate(blocks):
   while len(seen[i])<steps:
    try:F=next(walks[i])
    except StopIteration:break
    if F in seen[i]:continue
    seen[i].add(F);profiles[i].update(open95_profiles(E,parts[i],F,parts[i][2]))
  z=net95_fixed_join(blocks,links,profile_override=profiles)
  print('OPEN NETWORK95 repair',steps,z,flush=True)
  if z[0]=='PASS':return z
 return z

def net95_edge_digest(E):
 return hashlib.sha256(';'.join(f'{a},{b}' for a,b in E).encode()).hexdigest()

# Each 7-bit word is six matching memberships and one parity-fill bit.
# Certificates discovered by open multi-cap profiles, except reversed
# 516-vertex ring (offline localized MILP). Replay uses stdlib integers only;
# neither solver status nor failure of a sampled pool is a proof of impossibility.
ORIGINAL95_CERTS = [
 (['PM5-Fig1-34', 'PM5-Fig1-46', 'Goldberg5', 'Generated_graphs.38.06.sn.cyc4.g6#1'], False, 150, 225,
  '48f0b8d590603341d9130ab1008ecf537c8d4482b0f6d3a0398e5df5a089b891',
  'open multi-cap affine profile, 32-stage',
  [3, 112, 20, 73, 34, 9, 20, 9, 112, 76, 73, 6, 98, 17, 76, 98, 73, 20, 112, 3, 3, 76, 112, 34, 104, 82, 5, 6, 81, 88, 100, 97, 74, 36, 81, 82, 12, 3, 76, 104, 84, 6, 97, 18, 33, 112, 12, 97, 82, 34, 17, 6, 104, 5, 81, 6, 76, 34, 112, 3, 84, 73, 17, 12, 74, 100, 5, 82, 104, 97, 10, 81, 88, 100, 98, 5, 17, 76, 10, 36, 81, 104, 6, 82, 104, 81, 81, 34, 100, 88, 3, 9, 82, 20, 97, 74, 6, 104, 5, 112, 74, 112, 76, 3, 112, 76, 98, 5, 104, 84, 82, 97, 6, 3, 76, 33, 84, 10, 73, 34, 112, 81, 100, 104, 81, 6, 3, 76, 112, 104, 84, 3, 88, 5, 3, 98, 88, 9, 100, 88, 3, 82, 100, 9, 82, 100, 88, 104, 5, 6, 98, 73, 18, 20, 73, 6, 76, 97, 112, 112, 73, 6, 6, 104, 81, 5, 98, 88, 81, 6, 104, 82, 33, 9, 84, 10, 20, 33, 74, 20, 74, 97, 5, 98, 6, 88, 81, 12, 104, 81, 97, 88, 81, 6, 88, 6, 97, 6, 81, 104, 6, 6, 97, 81, 104, 104, 6, 73, 36, 82, 97, 6, 88, 76, 88, 74, 3, 5, 88, 104, 84, 98, 76, 98, 112]),
 (['Z150', 'Z150', 'putman-112-main', 'putman-112-d3'], False, 516, 774,
  'b66ea6dd376712517769ea876566a6c48da74969f943ee9f533a6d70791925e7',
  'open multi-cap affine profile, 64-stage',
  [112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 9, 82, 100, 84, 98, 9, 98, 34, 20, 76, 82, 33, 97, 12, 17, 12, 5, 88, 74, 18, 100, 3, 84, 104, 33, 73, 6, 112, 84, 34, 9, 98, 34, 20, 73, 6, 112, 112, 73, 84, 73, 73, 18, 100, 6, 112, 73, 112, 112, 6, 76, 82, 33, 97, 76, 3, 12, 5, 74, 88, 82, 36, 81, 6, 104, 97, 73, 6, 112, 6, 112, 73, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 18, 100, 84, 34, 9, 98, 34, 20, 12, 18, 33, 33, 12, 17, 12, 5, 88, 74, 18, 100, 3, 84, 104, 33, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 18, 84, 34, 9, 98, 34, 12, 18, 33, 12, 17, 12, 5, 88, 74, 18, 100, 3, 84, 33, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 18, 84, 34, 9, 98, 34, 12, 18, 33, 12, 17, 12, 5, 88, 74, 18, 100, 3, 84, 33, 73, 6, 84, 34, 9, 98, 34, 73, 6, 112, 73, 84, 73, 73, 18, 6, 112, 73, 112, 112, 76, 82, 97, 76, 3, 12, 5, 74, 88, 82, 36, 81, 6, 97, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 84, 34, 18, 100, 73, 100, 100, 18, 3, 84, 104, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 97, 104, 73, 6, 112, 6, 112, 73, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 84, 34, 18, 100, 73, 100, 100, 18, 3, 84, 104, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 97, 104, 73, 6, 112, 6, 112, 73, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 84, 34, 18, 100, 73, 100, 100, 18, 3, 84, 104, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 97, 104, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 84, 18, 100, 73, 100, 100, 3, 84, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 104, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 84, 18, 100, 73, 100, 100, 3, 84, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 104, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 84, 18, 100, 73, 100, 100, 3, 84, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 104, 97, 98, 76, 17, 18, 73, 100, 20, 17, 34, 12, 74, 76, 81, 34, 34, 81, 20, 9, 97, 104, 84, 3, 98, 88, 5, 6, 6, 104, 112, 73, 76, 5, 98, 88, 20, 33, 10, 82, 76, 81, 97, 18, 6, 6, 73, 100, 81, 10, 104, 100, 74, 17, 81, 5, 112, 36, 5, 98, 88, 74, 112, 36, 20, 74, 97, 5, 82, 104, 73, 3, 104, 84, 84, 3, 84, 10, 76, 112, 34, 81, 73, 73, 36, 82, 74, 112, 6, 10, 97, 36, 17, 73, 88, 100, 3, 74, 112, 6, 33, 20, 76, 82, 112, 98, 5, 104, 6, 81, 73, 98, 88, 5, 17, 76, 10, 6, 81, 104, 34, 84, 73, 97, 36, 74, 81, 82, 112, 5, 6, 74, 5, 5, 112, 104, 104, 5, 82, 74, 5, 82, 74, 112, 33, 84, 76, 76, 33, 82, 74, 112, 3, 112, 73, 76, 3, 33, 98, 88, 100, 10, 20, 97, 73, 6, 112, 88, 98, 5, 20, 104, 82, 5, 82, 9, 100, 74, 20, 34, 97, 74, 12, 76, 112, 3, 5, 98, 88, 81, 3, 88, 88, 100, 100, 100, 88, 3, 3, 88, 100, 3, 97, 20, 88, 6, 100, 98, 88, 97, 18, 76, 73, 88, 97, 6, 3, 100, 84, 104, 20, 73, 98, 18, 33, 12, 74, 33, 74, 84, 18, 112, 5, 9, 76, 3, 97, 18, 76, 76, 97, 18, 76, 3, 112, 112, 74, 76, 3, 97, 97, 88, 6, 100, 74, 17, 20, 82, 100, 104, 5, 81, 81, 104, 82, 100, 9, 10, 18, 97, 76, 97, 76, 6, 6, 97, 88, 18, 97, 76, 88, 82, 104, 5, 33, 5, 82, 98, 98, 88, 20, 73, 10, 3, 112, 76, 6, 81, 100, 73, 36, 34, 84, 81, 17, 98, 76, 9, 100, 82, 10, 81, 12, 98, 12, 17, 17, 98, 81, 12, 98, 34, 82, 76, 33, 73, 6, 112, 6, 73, 112, 88, 98, 5, 6, 73, 112]),
 (['Z150', 'Z150', 'putman-112-main', 'putman-112-d3'], True, 516, 774,
  'b1d399fe7773eb74ddc47aa4b3090d15592ff28c946bb5d7ed50b3090b9cf054',
  'offline SciPy/HiGHS MILP discovery, radius 4; exact integer replay',
  [6, 73, 6, 73, 6, 112, 73, 6, 112, 112, 9, 82, 100, 84, 98, 73, 34, 98, 20, 76, 82, 33, 33, 76, 17, 76, 76, 81, 3, 3, 76, 34, 76, 81, 112, 73, 6, 112, 84, 34, 9, 98, 34, 20, 73, 6, 112, 112, 73, 84, 73, 73, 18, 100, 6, 112, 73, 112, 112, 6, 76, 82, 33, 97, 76, 3, 12, 5, 74, 88, 82, 36, 81, 6, 104, 97, 73, 6, 112, 6, 112, 73, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 18, 100, 84, 34, 9, 98, 34, 20, 12, 18, 33, 33, 12, 17, 12, 5, 88, 74, 18, 100, 3, 84, 104, 33, 84, 34, 3, 104, 88, 100, 97, 5, 74, 17, 12, 82, 100, 73, 18, 84, 34, 9, 98, 34, 12, 18, 33, 12, 17, 12, 9, 84, 82, 18, 73, 34, 76, 33, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 18, 84, 34, 9, 98, 34, 12, 18, 33, 12, 17, 12, 5, 88, 74, 18, 100, 3, 84, 33, 73, 6, 84, 34, 9, 98, 34, 73, 6, 112, 73, 84, 73, 73, 18, 6, 112, 73, 112, 112, 76, 82, 97, 76, 3, 12, 5, 74, 88, 82, 36, 81, 6, 97, 6, 73, 6, 73, 6, 112, 73, 6, 112, 112, 73, 84, 34, 18, 100, 73, 100, 100, 18, 3, 84, 104, 104, 3, 88, 3, 3, 88, 76, 76, 3, 100, 3, 88, 112, 73, 6, 112, 6, 112, 73, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 84, 34, 18, 100, 73, 100, 100, 18, 3, 84, 104, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 97, 104, 73, 6, 112, 6, 112, 73, 112, 112, 6, 73, 6, 112, 112, 73, 6, 73, 73, 84, 34, 18, 100, 73, 100, 100, 18, 3, 84, 104, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 97, 104, 82, 36, 5, 104, 88, 98, 97, 3, 76, 17, 10, 84, 98, 73, 84, 18, 100, 73, 100, 100, 3, 84, 104, 3, 88, 3, 9, 82, 84, 84, 9, 100, 3, 104, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 84, 18, 100, 73, 100, 100, 3, 84, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 104, 73, 6, 6, 112, 73, 112, 112, 73, 6, 112, 73, 6, 73, 73, 84, 18, 100, 73, 100, 100, 3, 84, 104, 3, 88, 3, 74, 17, 5, 84, 34, 12, 82, 104, 74, 74, 100, 17, 17, 74, 100, 5, 17, 34, 12, 74, 76, 81, 34, 34, 81, 20, 9, 97, 104, 84, 3, 98, 88, 5, 6, 6, 104, 112, 73, 76, 5, 98, 88, 20, 33, 10, 82, 76, 81, 97, 18, 6, 6, 73, 100, 81, 10, 104, 100, 74, 17, 81, 5, 112, 36, 5, 98, 88, 74, 112, 36, 20, 74, 97, 5, 82, 104, 73, 3, 104, 84, 84, 3, 84, 10, 76, 112, 34, 81, 73, 73, 36, 82, 74, 112, 6, 10, 97, 36, 17, 73, 88, 100, 3, 74, 112, 6, 33, 20, 76, 82, 112, 98, 5, 104, 6, 81, 73, 98, 88, 5, 17, 76, 10, 6, 81, 104, 34, 84, 73, 97, 36, 74, 81, 82, 112, 5, 6, 74, 5, 5, 112, 104, 104, 5, 82, 74, 5, 82, 74, 112, 33, 84, 76, 76, 33, 82, 74, 112, 3, 112, 73, 76, 3, 33, 98, 88, 100, 10, 20, 74, 74, 5, 112, 112, 74, 5, 5, 104, 82, 5, 82, 9, 100, 74, 20, 34, 97, 74, 12, 76, 112, 3, 5, 98, 88, 81, 3, 88, 88, 100, 100, 100, 88, 3, 3, 88, 100, 3, 97, 20, 88, 6, 100, 98, 88, 97, 18, 76, 73, 88, 97, 6, 3, 100, 84, 104, 20, 73, 98, 18, 33, 12, 74, 33, 74, 84, 18, 112, 5, 9, 76, 3, 97, 18, 76, 76, 97, 18, 76, 3, 112, 112, 74, 76, 3, 97, 97, 88, 6, 100, 74, 17, 20, 82, 100, 104, 5, 81, 81, 104, 82, 100, 9, 10, 18, 97, 76, 97, 76, 6, 6, 97, 88, 18, 97, 76, 88, 82, 104, 5, 33, 5, 82, 98, 98, 88, 20, 73, 10, 3, 112, 76, 6, 81, 100, 73, 36, 34, 84, 81, 17, 98, 76, 9, 100, 82, 10, 81, 12, 98, 12, 17, 17, 98, 81, 12, 98, 34, 82, 76, 33, 73, 112, 73, 112, 112, 112, 5, 112, 5, 112, 112, 112]),
 (['putman-112-main', 'putman-112-d3', 'G52a', 'G52b', 'PM5-Fig1-34', 'PM5-Fig1-46', 'Goldberg5', 'Generated_graphs.38.06.sn.cyc4.g6#1'], False, 470, 705,
  '0d0a6bbc071ca4206be9f3e4651c02d612f502d5a9a0fa61b1998b4dbb0ccc14',
  'open multi-cap affine profile, 256-stage',
  [104, 100, 3, 88, 84, 97, 10, 82, 100, 88, 3, 81, 98, 5, 100, 84, 9, 74, 33, 36, 36, 10, 17, 20, 9, 34, 18, 82, 104, 12, 97, 34, 3, 76, 112, 18, 73, 100, 84, 73, 18, 6, 112, 73, 73, 6, 73, 18, 100, 100, 74, 100, 17, 17, 82, 9, 74, 5, 82, 104, 98, 88, 76, 76, 98, 17, 5, 82, 104, 33, 82, 73, 36, 5, 34, 84, 10, 73, 84, 112, 6, 74, 74, 112, 5, 73, 84, 33, 97, 10, 88, 6, 98, 100, 88, 3, 97, 12, 81, 17, 36, 76, 98, 112, 82, 5, 88, 6, 97, 73, 98, 81, 12, 5, 88, 112, 104, 3, 84, 100, 73, 18, 6, 97, 20, 74, 76, 9, 34, 33, 34, 20, 17, 12, 98, 34, 81, 76, 98, 84, 9, 17, 12, 98, 76, 17, 17, 98, 76, 17, 12, 34, 20, 10, 34, 9, 81, 17, 34, 20, 74, 36, 104, 100, 81, 10, 6, 73, 112, 82, 74, 17, 100, 5, 100, 74, 81, 3, 88, 112, 76, 74, 6, 81, 104, 34, 20, 9, 97, 97, 20, 6, 88, 81, 73, 6, 112, 97, 12, 82, 98, 74, 36, 5, 112, 74, 74, 5, 74, 36, 81, 81, 82, 104, 5, 12, 97, 81, 98, 81, 12, 98, 82, 104, 5, 6, 98, 81, 12, 88, 10, 100, 81, 100, 81, 3, 88, 100, 100, 3, 88, 100, 81, 10, 74, 17, 5, 112, 98, 98, 5, 88, 74, 17, 100, 76, 104, 6, 3, 84, 100, 112, 74, 33, 18, 12, 73, 81, 104, 6, 100, 10, 82, 82, 100, 9, 81, 104, 6, 5, 81, 12, 98, 104, 82, 97, 84, 36, 73, 81, 74, 6, 6, 97, 88, 20, 73, 112, 76, 18, 3, 112, 100, 36, 74, 81, 5, 82, 104, 9, 9, 98, 36, 18, 74, 88, 97, 76, 112, 3, 5, 97, 88, 6, 33, 97, 6, 81, 74, 20, 10, 6, 73, 112, 84, 34, 74, 33, 112, 5, 76, 3, 76, 81, 82, 104, 84, 97, 34, 73, 84, 73, 3, 104, 6, 88, 100, 18, 112, 73, 6, 20, 98, 73, 98, 6, 112, 88, 97, 88, 5, 82, 100, 73, 74, 17, 100, 17, 9, 82, 100, 18, 36, 74, 100, 17, 88, 3, 100, 3, 9, 76, 98, 84, 104, 5, 100, 88, 100, 3, 100, 3, 88, 84, 3, 104, 76, 112, 3, 112, 104, 84, 5, 82, 5, 74, 74, 17, 5, 98, 74, 112, 5, 112, 98, 88, 76, 17, 76, 3, 3, 76, 112, 17, 98, 12, 34, 97, 82, 73, 6, 88, 5, 98, 73, 36, 112, 6, 73, 6, 36, 82, 81, 74, 81, 104, 81, 6, 98, 12, 17, 76, 100, 112, 73, 18, 33, 76, 98, 73, 73, 84, 6, 112, 73, 112, 5, 88, 112, 74, 6, 97, 88, 6, 112, 73, 5, 98, 84, 104, 3, 6, 98, 5, 88, 12, 81, 33, 74, 18, 100, 74, 17, 33, 12, 112, 6, 74, 5, 100, 88, 97, 82, 33, 18, 12, 33, 9, 36, 17, 12, 18, 18, 33, 36, 9, 74, 81, 82, 100, 98, 84, 5, 88, 112, 3, 76, 104, 5, 98, 104, 6, 82, 5, 76, 33, 112, 3, 73, 98, 20, 88, 10, 33, 20, 10, 6, 112, 73, 81, 104, 100, 3, 88, 76, 82, 5, 98, 73, 100, 18, 76, 97, 82, 73, 18, 97, 84, 10, 82, 9, 6, 81, 100, 9, 100, 82, 100, 104, 88, 3, 98, 84, 5, 76, 18, 97, 34, 81, 73, 104, 84, 84, 104, 3, 6, 104, 3, 84, 6, 104, 81, 73, 112, 6, 97, 88, 10, 100, 82, 5, 10, 81, 12, 74, 112, 100, 33, 18, 73, 74, 100, 17, 81, 6, 104, 84, 3, 104, 10, 97, 97, 82, 18, 76, 9, 100, 36, 73, 82, 84, 3, 5, 104, 84, 104, 104, 82, 84, 104, 82, 5, 104, 5, 82, 3, 84, 104, 5, 5, 82, 82, 104, 104, 3, 112, 74, 5, 84, 3, 104, 3, 9, 112, 84, 36, 10, 74, 88, 104, 17, 3, 104, 20, 34, 76, 10, 20, 100, 33, 88, 3, 84, 12, 34]),
 (['putman-112-main', 'putman-112-d3', 'G52a', 'G52b', 'PM5-Fig1-34', 'PM5-Fig1-46', 'Goldberg5', 'Generated_graphs.38.06.sn.cyc4.g6#1'], True, 470, 705,
  '943f6be0a5ed00f24bd828dddc74630432c4c9e9b15881b020815561efae74d1',
  'open multi-cap affine profile, 128-stage',
  [100, 112, 73, 6, 18, 97, 76, 74, 3, 84, 104, 112, 3, 104, 81, 84, 104, 73, 34, 6, 6, 73, 112, 84, 104, 3, 81, 82, 5, 76, 33, 3, 98, 20, 73, 10, 100, 81, 88, 36, 74, 82, 73, 36, 100, 18, 100, 10, 81, 17, 36, 17, 10, 74, 74, 100, 100, 82, 104, 5, 33, 76, 84, 84, 34, 73, 81, 104, 6, 3, 97, 76, 18, 88, 3, 112, 100, 104, 84, 6, 81, 97, 97, 6, 88, 104, 84, 10, 73, 6, 100, 18, 3, 81, 12, 98, 33, 84, 104, 18, 73, 12, 33, 81, 112, 74, 84, 104, 3, 6, 6, 73, 112, 81, 104, 10, 98, 5, 88, 82, 33, 76, 20, 3, 88, 100, 112, 100, 3, 3, 3, 88, 76, 112, 3, 3, 76, 112, 3, 88, 100, 76, 112, 3, 112, 76, 76, 3, 112, 76, 112, 3, 100, 88, 73, 18, 6, 6, 73, 100, 88, 97, 98, 98, 76, 17, 17, 100, 74, 88, 17, 76, 98, 100, 3, 112, 76, 112, 76, 74, 5, 17, 81, 104, 6, 82, 12, 97, 34, 74, 5, 97, 20, 88, 88, 97, 6, 74, 5, 112, 98, 98, 17, 88, 5, 97, 100, 88, 98, 20, 73, 74, 97, 88, 6, 82, 12, 100, 9, 100, 81, 10, 98, 88, 5, 3, 74, 97, 20, 112, 88, 6, 33, 5, 98, 74, 112, 5, 5, 74, 112, 5, 98, 88, 88, 97, 5, 98, 74, 10, 17, 36, 76, 33, 82, 84, 84, 74, 73, 34, 82, 112, 73, 84, 104, 3, 5, 33, 20, 10, 20, 10, 74, 10, 20, 33, 33, 84, 74, 33, 36, 9, 18, 81, 18, 36, 12, 97, 76, 6, 88, 104, 112, 5, 74, 98, 84, 3, 73, 82, 112, 6, 5, 5, 112, 74, 73, 82, 36, 104, 33, 18, 20, 10, 97, 33, 20, 33, 82, 76, 12, 76, 33, 82, 100, 98, 88, 112, 76, 17, 74, 6, 112, 73, 3, 76, 84, 104, 9, 98, 82, 36, 18, 97, 5, 6, 5, 112, 82, 104, 9, 100, 34, 20, 3, 76, 81, 6, 88, 97, 6, 82, 12, 97, 12, 6, 88, 81, 104, 81, 98, 73, 73, 112, 20, 98, 73, 98, 112, 6, 73, 6, 73, 20, 33, 10, 76, 82, 112, 3, 74, 100, 81, 36, 73, 112, 98, 100, 81, 104, 82, 9, 84, 6, 73, 112, 36, 82, 73, 82, 112, 6, 5, 74, 5, 104, 104, 6, 104, 3, 5, 82, 112, 74, 6, 73, 100, 88, 97, 12, 17, 74, 100, 20, 97, 74, 97, 100, 17, 88, 3, 88, 6, 112, 98, 76, 5, 88, 112, 74, 73, 6, 97, 18, 100, 20, 98, 73, 88, 5, 6, 97, 81, 82, 36, 74, 112, 73, 104, 82, 97, 18, 76, 18, 97, 18, 6, 81, 88, 97, 6, 104, 81, 6, 88, 97, 6, 104, 74, 112, 5, 76, 84, 9, 98, 104, 3, 81, 36, 6, 88, 100, 3, 73, 112, 5, 104, 88, 98, 100, 81, 6, 73, 97, 84, 3, 104, 34, 73, 112, 84, 3, 74, 33, 20, 97, 10, 33, 88, 6, 76, 81, 97, 18, 84, 104, 3, 6, 97, 76, 74, 84, 81, 36, 76, 34, 3, 112, 104, 82, 5, 73, 74, 112, 84, 73, 5, 98, 88, 82, 104, 36, 17, 10, 76, 3, 84, 97, 88, 100, 3, 76, 112, 18, 100, 74, 74, 100, 112, 3, 100, 17, 76, 3, 100, 88, 73, 18, 98, 98, 5, 73, 18, 20, 18, 76, 97, 73, 100, 18, 88, 5, 98, 88, 98, 3, 20, 73, 73, 88, 6, 97, 112, 76, 97, 97, 6, 76, 112, 88, 97, 76, 3, 6, 6, 88, 112, 112, 73, 6, 88, 3, 100, 104, 81, 6, 5, 74, 112, 84, 104, 10, 33, 3, 84, 84, 74, 104, 6, 81, 97, 88, 74, 36, 5, 98, 112, 5, 81, 36, 5, 74, 36, 74, 81, 74, 5, 112, 74, 74, 81, 5, 112, 112, 74, 34, 17, 12, 81, 74, 36, 3, 5, 73, 20, 3, 88, 3, 5, 73, 20, 10, 81, 5, 76, 6, 88, 6, 17, 73, 100, 98, 3, 20, 88]),
]

def strong_original95():
 # Original topology, not rewired: check graph digest, looplessness,
 # cubicity, connectedness and bridgelessness, then exact integer witnesses.
 checked={}
 for names,reverse,nv,ne,digest,method,masks in ORIGINAL95_CERTS:
  B,L=net95_skeleton(names,'ring',3,reverse)
  E,N=net94_topology(B,L)
  assert (N,len(E),net95_edge_digest(E))==(nv,ne,digest)
  assert len(masks)==ne and all(isinstance(m,int) and 0<=m<128 for m in masks)
  F=[sum(((m>>k)&1)<<e for e,m in enumerate(masks)) for k in range(6)]
  J=sum(((m>>6)&1)<<e for e,m in enumerate(masks))
  verify95(E,F,(0,1,2),J);assert parity(E,F[:3])
  checked[nv,reverse]=(E,L,masks)
  print('ORIGINAL95 CERT PASS',nv,ne,reverse,digest,method,flush=True)
 # Check localized exact repair: identity and reverse have identical internal
 # edge occurrences. Only seams change endpoints; all altered witness masks
 # lie within radius 4 of the reversed seam endpoints.
 Ei,Li,Mi=checked[516,False];Er,Lr,Mr=checked[516,True]
 no=3*len(Lr)
 assert len(Li)==len(Lr) and Ei[:-no]==Er[:-no]
 starts={v for e in Er[-no:] for v in e}
 assert starts=={v for e in Ei[-no:] for v in e}
 adj={v:set() for e in Er for v in e}
 for a,b in Er:adj[a].add(b);adj[b].add(a)
 dist={v:0 for v in starts};layer=starts
 for j in range(1,5):
  layer={u for v in layer for u in adj[v] if u not in dist}
  dist.update(dict.fromkeys(layer,j))
 changed=[e for e,(a,b) in enumerate(zip(Mi,Mr)) if a!=b]
 bits=sum((a^b).bit_count() for a,b in zip(Mi,Mr))
 assert len(changed)==94 and bits==273
 assert all(any(v in dist for v in Er[e]) for e in changed)
 print('ORIGINAL95 reverse 516v localized repair',len(changed),'changed edge masks',bits,'changed bits, radius <=4',flush=True)
 print('ORIGINAL95 all 5 exact repairs; all 18 original graphs have ASC witnesses',flush=True)

if __name__=='__main__':
 treelike94()
 saturation95()
 assert len(SATS95)==17 and sum(len(v[1]) for v in SATS95.values())==518
 crosspairs95()
 lukotka95()
 index_stress95()
 networks95()
 print('REPLAY95 PASS',flush=True)
