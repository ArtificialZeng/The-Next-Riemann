from itertools import permutations,product
from fractions import Fraction as Q
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def mul(A,B):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
I=((1,0),(0,1))
def tr(A):return A[0][0]+A[1][1]
def rep(p):
 b=lambda i:tuple(int(p[i]==j)-int(p[2]==j) for j in range(2))
 x,y=b(0),b(1);return ((x[0],y[0]),(x[1],y[1]))
def comp(p,q):return tuple(p[q[i]] for i in range(3))
def inv(p):return tuple(p.index(i) for i in range(3))
P=list(permutations(range(3)))
for a,b in product(P,repeat=2):
 ck(mul(rep(a),rep(b))==rep(comp(a,b)));ck(mul(rep(a),rep(inv(a)))==I)
def word(a,b,w):
 out=I;T=[rep(a),rep(inv(a)),rep(b),rep(inv(b))]
 for l in w:out=mul(out,T[l])
 return tr(out)
def contraction(a,b,w):
 A=[rep(a),rep(inv(a))];B=[rep(b),rep(inv(b))];val=0
 for ix in product(range(2),repeat=len(w)):
  x=y=1
  for j,l in enumerate(w):
   i,k=ix[j],ix[(j+1)%len(w)]
   if l<2:x*=A[l][i][k]
   else:y*=B[l-2][i][k]
  val+=x*y
 return val
for a,b in product(P,repeat=2):
 for length in range(1,5):
  for w in product(range(4),repeat=length):ck(word(a,b,w)==contraction(a,b,w))
a=(1,0,2);b=(0,2,1)
ck(tr(rep(a))==tr(rep(b))==0);ck(tr(mul(rep(a),rep(b)))==-1)
ck(Q(sum(word(u,v,(0,2)) for u,v in product((a,b),repeat=2)),4)==Q(1,2))
ck(Q(sum(word(u,u,(0,2)) for u in (a,b)),2)==2)
ck(Q(sum(word(u,v,(0,2)) for u,v in ((a,b),(b,a))),2)==-1)
edges={};tot=0
for g,h,k in product(P,repeat=3):
 x,y,z=comp(inv(g),h),comp(inv(h),k),comp(inv(k),g)
 ck(comp(comp(x,y),z)==(0,1,2));tot+=tr(rep(comp(comp(x,y),z)))
 for i,j in ((0,1),(1,2),(0,2)):
  key=i,j,(x,y,z)[i],(x,y,z)[j];edges[key]=edges.get(key,0)+1
ck(len(edges)==108 and set(edges.values())=={6});ck(Q(tot,216)==2)
ck(Q(sum(tr(rep(comp(comp(x,y),z))) for x,y,z in product(P,repeat=3)),216)==0)
def p(u):
 u=Q(u);return ((u+1/u)/2,(u-1/u)/2,Q(0),Q(0))
def lor(a,b):return -a[0]*b[0]+sum(a[i]*b[i] for i in range(1,4))
v=(0,0,1,0);K=[]
for u in (1,16):
 row=[]
 for w in (2,32):
  x,y=p(u),p(w)
  ck(lor(x,x)==lor(y,y)==-1 and lor(v,v)==1)
  ck(lor(v,x)==lor(v,y)==0)
  D=-lor(x,y);ck(D==(Q(u,w)+Q(w,u))/2)
  row.append(int(Q(6,5)<=D<=Q(4,3)))
 K.append(row)
ck(K==[[1,0],[0,1]]);ck(K[0][0]*K[1][1]-K[0][1]*K[1][0]==1)
for m in range(1,101):
 u=Q(m+1,m);C=(u+1/u)/2
 ck(C-1==Q(1,2*m*(m+1)));ck(1/(C-1)==2*m*(m+1))
 for a in (Q(-1),Q(-3,5),Q(0),Q(3,5),Q(1)):
  ck(C*C-a*a==(C*C-1)+(1-a*a)>0);ck(C-abs(a)>0)
print(f"Tensor contraction and singular geometry: {checks} exact supporting checks")
