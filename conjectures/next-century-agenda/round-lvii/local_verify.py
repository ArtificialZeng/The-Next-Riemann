from itertools import combinations, product
from math import isqrt, gcd, prod
from fractions import Fraction as F
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def rank(M,p):
 M=[list(map(lambda x:x%p,row)) for row in M]
 if not M:return 0
 a=0
 for j in range(len(M[0])):
  b=next((b for b in range(a,len(M)) if M[b][j]),None)
  if b is None:continue
  M[a],M[b]=M[b],M[a]
  c=pow(M[a][j],-1,p)
  M[a]=[(x*c)%p for x in M[a]]
  for b in range(a+1,len(M)):
   c=M[b][j]; M[b]=[(x-c*y)%p for x,y in zip(M[b],M[a])]
  a+=1
  if a==len(M):break
 return a
def affine_count(forms,p,d):
 n=0
 for m in range(len(forms)+1):
  for I in combinations(forms,m):
   r=rank([a for a,b in I],p)
   s=rank([a+(b,) for a,b in I],p)
   if r==s:n+=(-1)**m*p**(d-r)
 return n
def brute(forms,p,d):
 return sum(all((sum(a_i*x_i for a_i,x_i in zip(a,x))+b)%p for a,b in forms) for x in product(range(p),repeat=d))
A=(((1,0),0),((0,1),0),((1,2),0))
B=(((1,0),0),((0,1),0),((1,2),2))
for p in [2,3,5,7,11,13,17]:
 for s in [A,B]:ck(affine_count(s,p,2)==brute(s,p,2))
 ck(affine_count(A,p,2)==(1 if p==2 else p*p-3*p+2))
 ck(affine_count(B,p,2)==(1 if p==2 else p*p-3*p+3))
 for m in range(1,3):
  for I,J in zip(combinations(A,m),combinations(B,m)):ck(brute(I,p,2)==brute(J,p,2))
for p in [2,3]:
 forms=[(a,b) for a in product(range(p),repeat=2) for b in range(p)]
 for m in range(1,4):
  for s in combinations(forms,m):ck(affine_count(s,p,2)==brute(s,p,2))
for p in [2,3,5,7,11,13,17,19,23,29,31]:
 for d in range(-p,p+1):
  R={n for n in range(p) if (n*n+d)%p==0}
  if p!=2:
   chi=0 if d%p==0 else (1 if pow(-d%p,(p-1)//2,p)==1 else -1)
   ck(len(R)==1+chi)
  else:ck(len(R)==1)
  for h in range(p):
   Q={(n-h)%p for n in R}; c=len(R&Q)
   expected=len(R) if h==0 else int(p!=2 and (h*h+4*d)%p==0)
   ck(c==expected)
   ck((c>0)==((h*h*(h*h+4*d))%p==0 and bool(R)))
   ck(len(R|Q)==2*len(R)-c)
   if len(R)==2:ck(prod((n+h)**2+d for n in R)%p==h*h*(h*h+4*d)%p)
   elif len(R)==1 and p!=2:
    n=next(iter(R));ck((((n+h)**2+d)**2)%p==h*h*(h*h+4*d)%p)
for p in [2,3,5,7,11]:
 for d in range(p):
  R={n for n in range(p) if (n*n+d)%p==0}; best=p+1
  for mask in range(1<<p):
   H={n for n in range(p) if mask>>n&1}
   U={n for n in range(p) if any(((n+h)**2+d)%p==0 for h in H)}
   if len(R)==0:pred=0
   elif len(R)==1:pred=len(H)
   else:
    r=next(iter(R)); pred=2*len(H)-len(H&{(h+2*r)%p for h in H})
    ck((len(U)==p)==(not any((a+2*r)%p in set(range(p))-H for a in set(range(p))-H)))
   ck(len(U)==pred)
   if len(U)==p:best=min(best,len(H))
  ck(best==(p+1 if not R else p if len(R)==1 else (p+1)//2))
def factors(n):
 return [p for p in range(2,n+1) if n%p==0 and all(p%a for a in range(2,isqrt(p)+1))]
for q in range(1,75):
 for P in [(lambda n:n,lambda n:n+2),(lambda n:n*n+1,lambda n:(n+2)**2+1),(lambda n:n*n+27,)]:
  nu={p:sum(any(f(a)%p==0 for f in P) for a in range(p)) for p in factors(q)}
  good=[a for a in range(q) if gcd(q,prod(f(a) for f in P))==1]
  frac=prod((1-F(v,p) for p,v in nu.items()),start=F(1))
  ck(F(len(good),q)==frac)
  if good:ck(sum((F(1,q)/frac for a in good),F(0))==1)
  for a in range(q):
   for p,v in nu.items():ck(len({n for n in range(p) if any(f(a+q*n)%p==0 for f in P)})==(p if a not in good and any(f(a)%p==0 for f in P) else 0))
for M in range(2,100,2):
 for p in [2,3,5,7,11,13,17,19]:
  nu=len({0,-M%p}); beta=(1-F(nu,p))/(1-F(1,p))**2
  if p==2:ck(beta==2)
  else:ck(beta==(1-F(1,(p-1)**2))*(F(p-1,p-2) if M%p==0 else 1))
for d in range(-60,61):
 if not d:continue
 candidates=set()
 for u in range(-abs(d),abs(d)+1):
  if u and d%u==0:
   v=d//u
   if (u+v)%2==0:
    y=(u+v)//2;x=(v-u)//2
    if y>=0:candidates.add((x,y))
 for x in range(-100,101):
  a=x*x+d
  if a>=0 and isqrt(a)**2==a:ck((x,isqrt(a)) in candidates)
 for x,y in candidates:ck(y*y-x*x==d)
for k in range(3,10):
 d=k-1; A=prod(p for p in [2,3,5,7,11,13,17,19] if p<=k)
 M=[tuple(int(i==j) for i in range(d)) for j in range(d)]+[(1,)+(A,)*(d-1)]
 for p in [2,3,5,7,11,13,17,19]:
  n=n2=0
  for s in range(k+1):
   for I in combinations(range(k),s):
    r=rank([M[i] for i in I],p); r1=rank([M[i]+(0,) for i in I],p);r2=rank([M[i]+(A*int(i==d),) for i in I],p)
    ck(r==r1)
    if s<k:ck(r==r2)
    if A%p and s<k:ck(r==s)
    n+=(-1)**s*p**(d-r)
    if r==r2:n2+=(-1)**s*p**(d-r)
  ck(n>0 and n2>0);ck(n-n2==((-1)**k if A%p else 0))
for m in range(1,101):
 p=27*m**3-2
 if all(p%a for a in range(2,isqrt(p)+1)):
  ck(p%3==1)
  g=next(a for a in range(2,p) if pow(a,(p-1)//3,p)!=1)
  z=pow(g,(p-1)//3,p); x=3*m%p
  R={x,x*z%p,x*z*z%p};ck(len(R)==3)
  for y in R:ck((y**3-2)%p==0)
print(f"Local density and norm geometry: {checks} exact supporting checks")
