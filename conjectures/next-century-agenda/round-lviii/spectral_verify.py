from fractions import Fraction as F
from math import comb
from itertools import permutations,product
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
for x,h in product(range(-20,21),range(1,21)):
 a=sum((-1)**(3-j)*comb(3,j)*F((x+j*h)**5,120*h**3) for j in range(4))
 ck(a==F(x*x,2)+F(3*x*h,2)+F(5*h*h,4))
ck(F(5,3)/2==F(5,6));ck(F(161,106)/2==F(161,212));ck(F(41,30)/2==F(41,60))
# Exact finite-group double-coset fiber and multiplicity checks on S3,S4
def mul(a,b):return tuple(a[j] for j in b)
def inv(a):return tuple(a.index(j) for j in range(len(a)))
def cyclic(a):
 i=tuple(range(len(a)));r=[i];t=a
 while t!=i:r.append(t);t=mul(t,a)
 return r
for d in (3,4):
 Q=list(permutations(range(d)))
 for a,b,q in product(Q,repeat=3):
  A=cyclic(a);B=cyclic(b);v={}
  for x,y in product(A,B):
   p=mul(mul(x,q),y);v[p]=v.get(p,0)+1
  ck(len(v)*v[q]==len(A)*len(B))
  ck(set(v.values())=={len(A)*len(B)//len(v)})
  for p in v:
   ck(set(mul(mul(x,p),y) for x in A for y in B)==set(v))
s=(1,0,2);Q=list(permutations(range(3)))
def char(p):return sum(i==j for i,j in enumerate(p))-1
tr=[char(mul(s,mul(mul(q,s),inv(q)))) for q in Q]
ck(tr.count(2)==2);ck(tr.count(-1)==4);ck(sum(tr)==0)
# Weighted Cauchy collision lower bound, sharp iff all weights equal.
for n in range(1,7):
 for w in product(range(1,5),repeat=n):
  a=sum(x*x for x in w);b=sum(w)**2
  ck(n*a>=b);ck((n*a==b)==(len(set(w))==1))
print(f"Spectral windows, erratum and finite quotient multiplicities: {checks} exact supporting checks")
