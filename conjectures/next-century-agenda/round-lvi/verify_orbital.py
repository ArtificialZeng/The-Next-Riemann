from collections import Counter
from fractions import Fraction as F
from math import isqrt, factorial
from itertools import product
def run():
 n=0
 def ck(v):
  nonlocal n
  assert v;n+=1
 def mul(g,h):
  x,y,z=g;X,Y,Z=h
  return x+X,y+Y,z+Z+x*Y
 def inv(g):
  x,y,z=g;return -x,-y,-z+x*y
 A=(1,0,0);B=(0,1,0);C=(0,0,1);Id=(0,0,0)
 def prod(xs):
  v=Id
  for x in xs:v=mul(v,x)
  return v
 for q in range(2,24):
  for j in range(q):
   h=j;ph=0
   h=(h-1)%q;ph-=h;h=(h+1)%q;ph+=h
   ck(h==j and ph%q==1)
  if q>=3:ck(1%q!=(-1)%q)
 for m in range(1,1101):
  k=isqrt(m);r=m-k*k
  z=prod([A]*k+[B]*k+[inv(A)]*k+[inv(B)]*k+[C]*r)
  ck(z==(0,0,m));ck(4*k+r<=6*k+2);ck(r<=2*k)
 for L in range(0,7):
  for w in product([A,B,C,inv(A),inv(B),inv(C)],repeat=L):
   g=prod(w);x,y,z=g
   ck(abs(z)<=L+L*(L-1)//2)
   ck(mul(g,inv(g))==Id)
 def fm(a,b):
  v=list(a)
  for x in b:
   if v and v[-1]==-x:v.pop()
   else:v.append(x)
  return tuple(v)
 def conv(A,B):
  C=Counter()
  for a,x in A.items():
   for b,y in B.items():C[fm(a,b)]+=x*y
  return C
 def star(A):return Counter({tuple(-i for i in reversed(a)):x for a,x in A.items()})
 T=Counter({(1,):1,(1,2):1});P=conv(star(T),T);Q=conv(T,star(T))
 ck(P==Counter({():2,(2,):1,(-2,):1}));ck(Q==Counter({():2,(1,2,-1):1,(1,-2,-1):1}))
 p=q=Counter({():1})
 for k in range(0,27):
  ck(sum(p.values())==4**k);ck(sum(q.values())==4**k)
  for m in range(-k,k+1):
   w=((2 if m>=0 else -2),)*abs(m)
   z=fm(fm((1,),w),(-1,))
   ck(p[w]==q[z]);ck((len(z)==abs(m)+2)==(m!=0))
  cut=sum(x for g,x in p.items() if len(g)<=1)-sum(x for g,x in q.items() if len(g)<=1)
  ck(cut==2*p[(2,)])
  p=conv(p,P);q=conv(q,Q)
 for k in range(31):
  for m in range(-k,k+1):
   aa=0 if (k-m)%2 else F((-1)**k, factorial((k-m)//2)*factorial((k+m)//2))
   bb=F(0)
   for j in range(k+1):
    if k==2*j+abs(m):bb=F((-1)**abs(m),factorial(j)*factorial(j+abs(m)))
   ck(aa==bb)
 # After integration four-times inverse squared displacement cancels kernel factor.
 for length in (F(1,3),F(1),F(7,2),F(9)):
  for m in range(-100,101):
   if m:
    ck(-length*(m*length)/4 * F(4)/(m*length)**2 == -F(1,m))
 for a in range(1,14):
  lo,hi=2**a,2**(a+1)
  ck(sum((F(1,j) for j in range(lo,hi)),F(0))>=F(1,2))
 return n
if __name__=='__main__':print(run())
