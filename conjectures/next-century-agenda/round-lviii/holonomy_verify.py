from fractions import Fraction as F
from math import gcd
one=(F(1),F(0),F(0),F(0));checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def qmul(a,b):
 w,x,y,z=a;v,p,q,r=b
 return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def qm(*args):
 a=one
 for b in args:a=qmul(a,b)
 return a
def tr(a):return 2*a[0]
def pw(a,n):
 if n<0:return pw(conj(a),-n)
 b=one
 while n:
  if n&1:b=qmul(b,a)
  a=qmul(a,a);n//=2
 return b
def norm2(a):return sum(x*x for x in a)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
for p in range(1,15):
 for q in range(3*p,3*p+20):
  if gcd(p,q)!=1:continue
  t=F(p,q);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
  A=(c,s,F(0),F(0));B=(c,F(0),s,F(0))
  ck(norm2(A)==norm2(B)==1);ck(1<tr(A)<2 and tr(A).denominator>1);ck(qm(A,conj(A))==qm(B,conj(B))==one)
  comm=qm(A,B,conj(A),conj(B));invcomm=qm(B,A,conj(B),conj(A));ck(qm(comm,invcomm)==one)
  ck(tr(comm)==2-4*s**4);ck(norm2(sub(comm,one))==4*s**4);ck(norm2(sub(A,one))==2-2*c==4*t*t/(1+t*t))
  for n in range(-8,9):
   W=pw(B,n);W1=conj(W);x=pw(B,2*n)[0]
   ck(tr(qm(A,W,A,W1))==2*(c*c-s*s*x));ck(tr(qm(A,W,conj(A),W1))==2*(c*c+s*s*x))
  Cp=qm(A,B,conj(A));Cm=qm(conj(A),B,A)
  ck(tr(Cp)==tr(Cm)==2*c);ck(tr(qm(A,Cp))==tr(qm(A,Cm))==tr(qm(A,B))==2*c*c)
  x=2*c*c-1;y=2*c*s
  ck(tr(qm(B,Cp))==tr(qm(B,Cm))==2*(c*c-s*s*x))
  ck(tr(qm(A,B,Cp))==2*(c**3-c*s*s*x-s**3*y));ck(tr(qm(A,B,Cm))==2*(c**3-c*s*s*x+s**3*y))
  ck(tr(qm(A,B,Cp))-tr(qm(A,B,Cm))==-8*c*s**4)
  ck(tr(qm(A,pw(B,2),A,pw(B,-2)))-tr(qm(A,B,A,conj(B)))==4*s*s*(1-x)*(x+F(1,2)))
  g=[A,B,Cp];W=[A,B,Cm];Wp=[qm(conj(g[i]),W[i],g[(i+1)%3]) for i in range(3)]
  ck(qm(*Wp)==qm(conj(g[0]),qm(*W),g[0]));ck(tr(qm(*Wp))==tr(qm(*W)))
  C=[qm(conj(g[i]),g[(i+1)%3]) for i in range(3)];ck(qm(*C)==one)
  if t==F(1,3):
   ck(tr(qm(A,B,A,conj(B)))==F(674,625));ck(tr(qm(A,pw(B,2),A,pw(B,-2)))==F(29486,15625));ck(tr(comm)==F(926,625));ck(tr(qm(A,B,Cp))==F(1400,3125));ck(tr(qm(A,B,Cm))==F(3992,3125))
  for n in range(1,9):
   D=pw(A,n);C=pw(B,n)
   ck(tr(D)==tr(C));ck(tr(qm(A,C,A,conj(C)))>tr(qm(A,D,A,conj(D))))
print(f"Dense holonomy and cycle trace identities: {checks} exact supporting checks")
