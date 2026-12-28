from itertools import combinations, product
from fractions import Fraction as F
from math import comb, factorial
def run():
 checks=0
 def ck(x):
  nonlocal checks
  assert x;checks+=1
 def cliff(j,s):
  a=(-1)**((s&((1<<j)-1)).bit_count())
  return s^(1<<j),a*(-1 if (s>>j)&1 else 1)
 def word(I,s):
  a=1
  for j in reversed(I):
   s,b=cliff(j,s);a*=b
  return s,a
 for m in range(1,6):
  d=2*m;J=tuple(range(d));allbits=(1<<d)-1
  for s in range(1<<d):
   p=s.bit_count()
   inv=sum(1 for i in range(d) if s>>i&1 for j in range(i) if not(s>>j&1))
   ck(word(J,s)==(s^allbits,(-1)**(inv+p*(p-1)//2)))
   ck(word(J+J,s)==(s,(-1)**m))
   for j in range(d):
    ck(word((j,j),s)==(s,-1))
    for k in range(j):
     a,b=word((j,k),s);c,e=word((k,j),s);ck(a==c and b==-e)
  for l in range(d+1):
   for I in combinations(J,l):
    coeff=[0]*(d+1)
    for s in range(1<<d):
     y,a=word(J+I,s)
     if y==s:coeff[s.bit_count()]+=a
    ck(coeff==([0]*(d+1) if l<d else [(-1)**m*comb(d,p) for p in range(d+1)]))
  ck(F(2**d,2**m)==2**m)
 for N in range(2,15):
  for periodic in (False,True):
   def shift(s,j,direction=1):
    y=list(s);y[j]+=direction
    if periodic:y[j]%=N
    elif not 0<=y[j]<N:return None
    return tuple(y)
   def delta_shift(s,j):
    t=shift(s,j);return (t,t[j]-s[j]) if t is not None else (None,0)
   a=0;count=0
   for s in product(range(N),repeat=2):
    t,b=delta_shift(s,1)
    if t is None:continue
    u,c=delta_shift(t,0)
    if u is None:continue
    v=shift(shift(u,0,-1),1,-1);ck(v==s);a+=b*c;count+=1
   ck(F(a,N*N)==(0 if periodic else F((N-1)**2,N*N)))
   ck(count==(N*N if periodic else (N-1)**2))
  for i,j in product(range(-3,4),repeat=2):
   cnt=sum(((x+i)%N,(y+j)%N)==(x,y) for x,y in product(range(N),repeat=2))
   ck(cnt==N*N*int(i%N==0 and j%N==0))
 for N in range(2,20):
  for n in range(-100,101):
   a,b=divmod(n,N);ck(0<=b<N and F(a)+F(b,N)==F(n,N))
   ck(F(a)+F(2*b+1,2*N)==F(2*n+1,2*N))
 for m in range(1,8):
  d=2*m;p=[F((-1)**k,factorial(k)*(2*k+1)) for k in range(7)];q=[F(1)]
  for _ in range(d):
   z=[F(0)]*min(7,len(p)+len(q)-1)
   for i,a in enumerate(q):
    for j,b in enumerate(p):
     if i+j<len(z):z[i+j]+=a*b
   q=z
  ck(q[0]==1 and q[1]==-F(d,3));ck(q[2]==F(d,10)+F(comb(d,2),9));r=[F(1)]
  for _ in range(d-1):
   z=[F(0)]*min(7,len(r)+len(p)-1)
   for i,a in enumerate(r):
    for j,b in enumerate(p):
     if i+j<len(z):z[i+j]+=a*b
   r=z
  for h in range(7):
   ck((d+2*h)*q[h]==d*sum(r[j]*F((-1)**(h-j),factorial(h-j)) for j in range(h+1)))
 return checks
if __name__=='__main__':print(run())
