from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import comb,prod
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def binary_rank(xs):
 piv={}
 for x in xs:
  while x:
   p=x.bit_length()-1
   if p in piv:x^=piv[p]
   else:piv[p]=x;break
 return len(piv)
def atlas(labels,r,k,binary=False):
 U=tuple(range(len(labels)))
 def good(a):return binary_rank(labels[i]for i in a)==r if binary else len({labels[i]for i in a})==r
 V=[]
 def rec(rem,rows):
  if len(rows)==k-1:
   if good(rem):V.append(rows+(rem,))
   return
  for a in combinations(rem,r):
   if good(a):rec(tuple(i for i in rem if i not in a),rows+(a,))
 rec(U,())
 adj=[set()for _ in V];bs=[[0]*comb(k,2)for _ in V];vset=set(V)
 for z,(i,j)in enumerate(combinations(range(k),2)):
  groups={}
  for x,v in enumerate(V):
   key=tuple(v[h]for h in range(k)if h not in(i,j));groups.setdefault(key,[]).append(x)
  for g in groups.values():
   for x in g:
    bs[x][z]=len(g);ck(not(adj[x]&set(g)));adj[x].update(y for y in g if y!=x)
 for x,v in enumerate(V):
  ck(len(adj[x])==sum(b-1 for b in bs[x]))
  for y in adj[x]:ck(x in adj[y] and sum(a!=b for a,b in zip(v,V[y]))==2)
  for a in range(k):
   for b in range(a+1,k):
    w=list(v);w[a],w[b]=w[b],w[a];ck(tuple(w) in vset)
 for q in range(k):
  f=[k*len(set(V[0][q])&set(v[0]))-r for v in V]
  for x,v in enumerate(V):
   ck(F(k,2)*f[x]==sum(F(k*(len(set(V[0][q])&set(v[0]))-len(set(V[0][q])&set(v[j]))),2)for j in range(1,k)))
 return V,adj,bs
def mul(p,q):
 a=[0]*(len(p)+len(q)-1)
 for i,x in enumerate(p):
  for j,y in enumerate(q):a[i+j]+=x*y
 return a
def characteristic(rows,factors):
 P=[1]
 for f,m in factors:
  for _ in range(m):P=mul(P,f)
 n=len(rows);ck(len(P)==n+1);traces=[0]*(n+1)
 for i in range(n):
  v=[0]*n;v[i]=1
  for j in range(1,n+1):
   v=[sum(c*v[h]for h,c in row)for row in rows];traces[j]+=v[i]
 for j in range(1,n+1):ck(j*P[j]+sum(P[j-h]*traces[h]for h in range(1,j+1))==0)
def lap(adj):return [[(i,len(a))]+[(j,-1)for j in a]for i,a in enumerate(adj)]
def linear(e,m):return([1,-e],m)
def baseK(V,scale=24):
 B=sorted({v[0]for v in V});ix={b:i for i,b in enumerate(B)};seen=[set()for _ in B]
 for a,b,c in V:seen[ix[a]].add(ix[b])
 rows=[[(j,scale//len(g))for j in g]for g in seen]
 for i,g in enumerate(seen):
  ck(scale%len(g)==0);ck(sum(c for _,c in rows[i])==scale)
  for j in g:ck(i in seen[j])
 return rows,Counter(map(len,seen))
def run():
 global checks
 checks=0
 U,A,_=atlas(list(range(6)),2,3)
 ck(len(U)==90 and Counter(map(len,A))=={15:90})
 characteristic(lap(A),[linear(e,m)for e,m in [(0,1),(18,52),(13,18),(10,9),(9,10)]])
 V,A,bs=atlas([0,0,1,1,2,2],2,3)
 ck(len(V)==48 and Counter(map(len,A))=={9:48})
 characteristic(lap(A),[linear(e,m)for e,m in [(0,1),(12,19),(10,6),(8,9),(6,10),(4,3)]])
 C=((0,2),(1,4),(3,5));D=((0,5),(1,2),(3,4));E=((0,3),(2,4),(1,5))
 q=lambda W:tuple(len(set(a)&set(b))for a in C for b in W)
 ck(q(D)==q(E)==(1,1,0,0,1,1,1,0,1));z=(1,1,0,0,0,2,1,1,0)
 ck(sum(q(V[j])==z for j in A[V.index(D)])==0);ck(sum(q(V[j])==z for j in A[V.index(E)])==1)
 f=[3*len(set(C[0])&set(v[0]))-2 for v in V]
 for i,a in enumerate(A):ck(len(a)*f[i]-sum(f[j]for j in a)==6*f[i])
 V,A,_=atlas([0,0,1,1,2,3],2,3)
 ck(len(V)==60 and sum(map(len,A))==684)
 characteristic(lap(A),[linear(e,m)for e,m in [(0,1),(16,2),(14,19),(12,4),(10,7),(8,4),(7,2),(6,3)]]+[([1,-25,146],2),([1,-22,104],1),([1,-33,344,-1116],4)])
 V,A,bs=atlas([3,5,9,6,10,12,3,5,9],3,3,True)
 ck(len(V)==384 and Counter(map(len,A))=={21:96,25:288});K,B=baseK(V);ck(B=={8:36,12:8})
 characteristic(K,[linear(e,m)for e,m in [(0,8),(24,1),(-12,8),(6,10),(-6,3)]]+[([1,0,-24],3),([1,-12,-72],1),([1,-6,-24],3)])
 V,A,bs=atlas([1,2,3,4,5,6,7,1,2],3,3,True)
 ck(len(V)==480 and Counter(map(len,A))=={25:384,29:96});K,B=baseK(V);ck(B=={8:36,12:16})
 characteristic(K,[linear(e,m)for e,m in [(0,19),(24,1),(12,3),(-12,8),(8,2),(4,2),(-4,1)]]+[([1,0,-72],3),([1,0,-48],2),([1,-8,-24],1),([1,-4,-24],2)])
 V,A,bs=atlas([3,5,9,6,10,12,3,5,9,16,16,16],4,3,True)
 ck(len(V)==2304 and Counter(map(len,A))=={45:576,53:1728});K,B=baseK(V,48);ck(B=={16:108,24:24})
 for r in range(1,12):
  for k in range(3,10):
   for j in range(1,r+1):
    a=F(prod(r-i for i in range(j)),prod((k-1)*r-i for i in range(j)));l=(-1)**j*a
    ck(1-l<=F(k,k-1));ck(1+(k-1)*l<=F(k,k-1))
 return checks
if __name__=='__main__':print(run())
