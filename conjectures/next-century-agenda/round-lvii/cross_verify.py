from fractions import Fraction as F
from math import comb,prod
from itertools import combinations,product
checks=0
def ck(ok):
 global checks
 assert ok
 checks+=1
def impow(r,h,d):
 return sum(F(comb(r,k))*h**(r-k)*(-d)**((k-1)//2) for k in range(1,r+1,2))
def p(r,h,d):return F((-1)**(r-1),r)*impow(r,h,d)
def rank(rows):
 a=[list(map(F,r)) for r in rows];i=0
 for j in range(len(a[0])):
  k=next((k for k in range(i,len(a)) if a[k][j]),None)
  if k is None:continue
  a[i],a[k]=a[k],a[i];v=a[i][j];a[i]=[x/v for x in a[i]]
  for k in range(i+1,len(a)):
   v=a[k][j]
   if v:a[k]=[x-v*y for x,y in zip(a[k],a[i])]
  i+=1
 return i
pairs=list(product(range(-1,3),[1,2,3]))
for J in range(1,6):
 for ps in combinations(pairs,J):
  a=[[p(r,h,d) for h,d in ps] for r in range(1,2*J)]
  ck(rank(a)==J)
for h,d,c,r in product(range(-3,4),[1,2,3,5],range(-3,4),range(1,12)):
 ck(p(r,h+c,d)==sum(p(j,h,d)*comb(r-1,j-1)*(-c)**(r-j) for j in range(1,r+1)))
for J in range(2,7):
 for ds in combinations([1,2,3,5,6,7,10,11],J):
  w=[F(1,prod(d-e for e in ds if d!=e)) for d in ds]
  for r in range(1,2*J):
   s=sum(a*p(r,0,d) for a,d in zip(w,ds))
   target=F((-1)**(J-1),2*J-1) if r==2*J-1 else F(0)
   ck(s==target)
for J,d,h0 in product(range(2,10),[1,2,3,5,6],range(-3,4)):
 hs=[h0+i for i in range(J)];w=[(-1)**i*comb(J-1,i) for i in range(J)]
 for r in range(1,J+1):
  s=sum(a*p(r,h,d) for a,h in zip(w,hs))
  ck(s==0 if r<J else s!=0)
for r in range(1,7):
 for a in range(1<<r):
  for b in range(1<<r):
   ck(sum((-1)**((g&(a^b)).bit_count()) for g in range(1<<r))==((1<<r) if a==b else 0))
def mul(x,y,d):return x[0]*y[0]-d*x[1]*y[1], x[0]*y[1]+x[1]*y[0]
for d,n in product([1,2,3,5,6,7,10,11],range(10,300)):
 a=(F(n*n-d,n*n+d),F(2*n,n*n+d));v=(F(1),F(0));w=4 if d==1 else 6 if d==3 else 2
 for j in range(w):v=mul(v,a,d)
 ck(v!=(F(1),F(0)));ck(a[0]**2+d*a[1]**2==1)
for r,a,b in product(range(1,15),range(1,15),range(1,15)):
 B=F(a,b);low=F(2**(r+1),r)/B;hi=-F(1,r)/B
 ck(low/-hi==2**(r+1));ck((2**(r+1)-1)/(r*(low+hi))==B)
print(f"Cross-field jets and inverse geometry: {checks} exact supporting checks")
