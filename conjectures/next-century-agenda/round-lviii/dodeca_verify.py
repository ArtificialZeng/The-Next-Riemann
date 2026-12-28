from fractions import Fraction as F
from itertools import product,combinations
class K:
 def __init__(self,a=0,b=0):self.a,self.b=F(a),F(b)
 def __add__(s,t):t=t if isinstance(t,K) else K(t);return K(s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return K(-s.a,-s.b)
 def __sub__(s,t):t=t if isinstance(t,K) else K(t);return s+-t
 def __mul__(s,t):t=t if isinstance(t,K) else K(t);return K(s.a*t.a+s.b*t.b,s.a*t.b+s.b*t.a+s.b*t.b)
 __rmul__=__mul__
 def __truediv__(s,t):t=t if isinstance(t,K) else K(t);c=K(t.a+t.b,-t.b);z=t*c;assert not z.b;return (s*c)*F(1,z.a)
 def __eq__(s,t):t=t if isinstance(t,K) else K(t);return s.a==t.a and s.b==t.b
 def __hash__(s):return hash((s.a,s.b))
 def __repr__(s):return f'({s.a},{s.b})'
def verify_dodecahedron():
 count=0
 def ck(x):
  nonlocal count
  assert x
  count+=1
 p=K(0,1);ck(p*p==p+1)
 vertices=[]
 for a,b in product((-1,1),repeat=2):
  v=(K(0),K(a),b*p);vertices.extend([v,v[1:]+v[:1],v[2:]+v[:2]])
 ck(len(set(vertices))==12)
 dot=lambda x,y:sum(a*b for a,b in zip(x,y))
 adj=set()
 for i,v in enumerate(vertices):
  ck(dot(v,v)==p+2)
  for j,w in enumerate(vertices):
   g=(dot(v,w)-p)/2
   ck(g in (K(1),K(0),-p,-p*p))
   if g==0:adj.add(tuple(sorted((i,j))))
 ck(len(adj)==30)
 tri=[s for s in combinations(range(12),3) if all(e in adj for e in combinations(s,2))]
 ck(len(tri)==20)
 diag=[-p,K(1),K(1),K(1)]
 def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
 I=[[K(int(i==j)) for j in range(4)]for i in range(4)]
 for v in vertices:
  n=[K(1),*v];R=[[I[i][j]-n[i]*n[j]*diag[j] for j in range(4)] for i in range(4)]
  ck(mul(R,R)==I)
  bd=[[diag[i]*I[i][j] for j in range(4)] for i in range(4)]
  ck(mul(mul(list(zip(*R)),bd),R)==bd)
 sel=[(K(0),K(1),p),(K(1),-p,K(0)),(-p,K(0),K(-1))]
 ck(all(v in vertices for v in sel))
 G=[[(dot(v,w)-p)/2 for w in sel]for v in sel]
 ck(G==[[K(1) if i==j else -p for j in range(3)] for i in range(3)])
 def ip(x,y):return sum(x[i]*G[i][j]*y[j] for i in range(3) for j in range(3))
 def r(i,v):
  w=list(v);w[i]=w[i]-2*sum(G[i][j]*v[j] for j in range(3));return w
 def act(word,v):
  for i in reversed(word):v=r(i,v)
  return v
 A=(0,1,0,1);B=(2,0,1,0,1,2);C=(0,2,0,2);D=(1,2,1,2);E=(1,0,2,0,2,1)
 def sch(word):
  v=0;out=[]
  for i in word:
   u=v^(1<<i)
   if not (i==0 or (i==1 and not v&1) or (i==2 and not v&3)):out.append((min(v,u),i,1 if v<u else -1))
   v=u
  ck(v==0)
  return out
 s=[sch(w) for w in (A,B,C,D,E)]
 ck(all(len(q)==1 for q in s[:4]));ck(len({q[0][:2] for q in s[:4]})==4)
 ck(len(s[4])==2);ck(sum(t[:2] in {q[0][:2] for q in s[:4]} for t in s[4])==1)
 w=[-(p*p),-(p*p),K(1)];norm=ip(w,w);ck(norm==K(3,4));ck(act(A,w)==w)
 wB=r(2,w);ck(act(B,wB)==wB)
 for g in ((),C,D):ck(ip(w,act(g,wB))/norm==K(-5,-8));ck(ip(act(g,wB),act(g,wB))==norm)
 for g in (C,D):ck(ip(w,act(g,w))/norm==K(-55,-88));ck(ip(act(g,w),act(g,w))==norm)
 wc=[-(p*p),K(1),-(p*p)];a=2+3*p;l=9+16*p
 ck(ip(w,wc)*ip(w,wc)/(norm*norm)==a);ck(ip(w,wc)==ip(wB,wc))
 prev=K(1);cur=l;pairprev=K(1)+2*p;paircur=pairprev
 for n in range(1,33):
  f=a-(a-1)*cur;fp=a-(a-1)*paircur
  for g in (C,D):
   ck(ip(w,act(g*n,w))/norm==f);ck(ip(w,act(g*n,wB))/norm==fp)
  prev,cur=cur,2*l*cur-prev;pairprev,paircur=paircur,2*l*paircur-pairprev
 # exact polar vertices and future timelike feet
 for i,j,k in tri:
  x=[p*(vertices[i][a]+vertices[j][a]+vertices[k][a])/(3*p+2) for a in range(3)]
  ck(dot(x,x)==3*p*p/(3*p+2))
  for t in (i,j,k):ck(dot(vertices[t],x)==p)
 for i,j in combinations(range(3),2):
  f=[K(0)]*3;f[i]=p;f[j]=K(1)
  ck(ip(f,f)==K(1)-p*p)
  ck(sum(G[i][a]*f[a] for a in range(3))==K(0))
  k=3-i-j;ck(sum(G[k][a]*f[a] for a in range(3))==-p*(p+1))
 # mark traces and projector overlap on infinite tower
 def mult(s,t):return tuple(s[tj] for tj in t)
 def inv(s):return tuple(s.index(i) for i in range(3))
 s=(1,0,2);t=(0,2,1);I3=(0,1,2);Cs=Ds=I3
 def tr(s):return sum(i==j for i,j in enumerate(s))-1
 for n in range(1,129):
  Cs=mult(Cs,s);Ds=mult(Ds,t)
  x=tr(mult(s,mult(mult(Cs,s),inv(Cs))));y=tr(mult(s,mult(mult(Ds,s),inv(Ds))))
  ck(tr(Cs)==tr(Ds));ck(x==2 and y==(-1 if n%2 else 2));ck(F(2+y,4)==(F(1,4) if n%2 else 1))
 return count
print(f"Closed arithmetic dodecahedral equal-length incidences: {verify_dodecahedron()} exact supporting checks")
