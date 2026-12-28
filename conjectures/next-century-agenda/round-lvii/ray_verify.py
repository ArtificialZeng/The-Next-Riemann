from itertools import product
from math import gcd,lcm,isqrt,prod
from fractions import Fraction as F
c=0
def ck(ok):
 global c
 assert ok
 c+=1
def mul(x,y,m,A,B):
 a,b=x;u,v=y
 return ((a*u+A*b*v)%m,(a*v+b*u+B*b*v)%m)
def norm(x,A,B):
 a,b=x;return a*a+B*a*b-A*b*b
def conj(x,m,B):return ((x[0]+B*x[1])%m,-x[1]%m)
def power(x,e,m,A,B):
 a=(1,0)
 for _ in range(e):a=mul(a,x,m,A,B)
 return a
def units(m,A,B):
 return [x for x in product(range(m),repeat=2) if gcd(norm(x,A,B),m)==1]
def quotient(m,A,B,global_units):
 U=units(m,A,B);G=[(a%m,b%m) for a,b in global_units]
 def rep(x):return min(mul(x,g,m,A,B) for g in G)
 R={rep(x) for x in U}
 def order(x):
  t=(1,0)
  for e in range(1,len(R)+1):
   t=mul(t,x,m,A,B)
   if rep(t)==rep((1,0)):return e
  return None
 return U,R,rep,order
pm=[(1,0),(-1,0)]
U,R,rep,order=quotient(5,-5,0,pm)
ck(len(U)==20);ck(len(R)==10)
ck(order((2,0))==2);ck(order((1,1))==5)
for x in U:ck(mul(x,conj(x,5,0),5,-5,0)==(norm(x,-5,0)%5,0))
logs={pow(2,i,5):i for i in range(4)}
def ch5(x,t,j):
 a,b=x;return (5*t*logs[a]+4*j*(b*pow(a,-1,5)%5))%20
for t,j in product(range(4),range(5)):
 ck(ch5((4,0),t,j)==10*(t%2))
 for x,y in product(U,repeat=2):
  ck(ch5(mul(x,y,5,-5,0),t,j)==(ch5(x,t,j)+ch5(y,t,j))%20)
 for x in U:ck((ch5(x,t,j)+ch5(conj(x,5,0),t,j))%20==10*(t*logs[x[0]]%2))
ck(ch5((2,1),1,0)==ch5((2,4),1,0)==5)
for j in range(1,5):ck(sorted(ch5((a,1),0,j)//4 for a in range(1,5))==list(range(1,5)))
U3,R3,r3,o3=quotient(3,-5,0,pm)
ck(len(U3)==4 and len(R3)==2 and o3((2,0))==1)
ck(not any(norm((a,b),-5,0)==2 for a,b in product(range(-10,11),repeat=2)))
ck(norm((2,0),-5,0)==4)
U,R,rep,order=quotient(5,-6,1,pm)
ck(len(U)==24 and len(R)==12)
g=(1,1);logs23={power(g,i,5,-6,1):i for i in range(24)}
ck(len(logs23)==24);ck(logs23[(4,0)]==12)
ck(logs23[(3,1)]==17)
ck(order((3,1))==12)
ck(sorted(logs23[((n-1)%5,2)]%6 for n in range(5))==list(range(1,6)))
for x in U:
 ck(conj(x,5,1)==power(x,5,5,-6,1))
 ck(mul(x,conj(x,5,1),5,-6,1)==(norm(x,-6,1)%5,0))
for s in range(24):
 ck(s*12%24==12*(s%2))
 for x,y in product(U,repeat=2):
  ck(s*logs23[mul(x,y,5,-6,1)]%24==(s*logs23[x]+s*logs23[y])%24)
U3,R3,r3,o3=quotient(3,-6,1,pm)
ck(len(U3)==4 and len(R3)==2 and o3((1,1))==2)
ck(norm((-2,1),-6,1)==8);ck(norm((0,1),-6,1)==6)
ck(not any(norm((a,b),-6,1)==2 for a,b in product(range(-10,11),repeat=2)))
eu=[(1,0),(-1,0),(0,1),(0,-1),(-1,-1),(1,1)]
U,R,rep,order=quotient(6,-1,-1,eu)
ck(len(U)==18 and len(R)==3)
ck(sorted(order(x) for x in R)==[1,3,3])
def prime(p):
 return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
for n in range(1,301):
 for t in (1,2):
  p=(t*n)**2+27
  if p>3 and prime(p):
   ck(gcd(t*n+3,6)==1);ck(rep(((t*n+3)%6,0))==rep((1,0)))
   ck(p%3==1 and pow(2,(p-1)//3,p)==1)
ck(prime(149))
for q in range(1,8):
 for N in (2*q,3*q+1,7*q+2):
  for start in range(q):
   for mode in range(6):
    w=[((i+1)*(mode+2))%(q+2) for i in range(q)]
    if not sum(w):w[0]=1
    f=[F((i*3+mode)%7-3,3) for i in range(q)]
    g=[F((n+mode)%11-5,7) if mode%2 else F(n,N) for n in range(N)]
    v=sum(abs(g[i]-g[i-1]) for i in range(1,N))
    total=sum(w[(start+i)%q] for i in range(N))
    marked=sum(w[(start+i)%q]*f[(start+i)%q]*g[i] for i in range(N))/total
    mu=sum(a*b for a,b in zip(w,f))/sum(w);target=mu*sum(g)/N
    ck(abs(marked-target)<=10*max(map(abs,f))*F(q,N)*(max(map(abs,g))+v))
def leg(a,p):
 a%=p
 if not a:return 0
 return 1 if pow(a,(p-1)//2,p)==1 else -1
for p in range(3,100):
 if not prime(p):continue
 for d in range(1,21):
  if d%p==0:continue
  vals=[leg(n*n+d,p) for n in range(p)]
  ck(sum(vals)==-1)
  if leg(-d,p)==1:ck(vals.count(0)==2 and F(sum(vals),p-2)==-F(1,p-2))
for d,D in ((3,3),(5,20),(23,23)):
 for X in range(1,7):
  ns=[n*n+d for n in range(1,X+1)];L=lcm(8,D,*ns);k=1
  while not prime(k*L+1):k+=1
  p=k*L+1;ck(p>max(ns) and leg(-d,p)==1)
  for a in ns:ck(leg(a,p)==1)
# Exact finite Kummer valuation compatibility check. Test prescribed rth-root
# exponent factors through column span for every relation, including dependent rows.
for r in (3,5,7):
 for V in (((1,0,1),(0,1,1)),((2,1,0),(1,0,2)),((1,2,3),(2,4,6))):
  for e in product(range(r),repeat=3):
   val=[sum(a*b for a,b in zip(row,e))%r for row in V]
   if not any(val):
    for b in product(range(r),repeat=2):
     cvec=[sum(bi*row[j] for bi,row in zip(b,V))%r for j in range(3)]
     ck(sum(x*y for x,y in zip(cvec,e))%r==0)
print(f"Ray-class, reciprocity and Kummer compatibility: {c} exact supporting checks")
