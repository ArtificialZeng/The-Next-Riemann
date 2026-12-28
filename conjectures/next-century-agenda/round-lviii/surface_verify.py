from fractions import Fraction as F
from itertools import product
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
I=(F(1),F(0),F(0),F(1));A=(F(2),F(0),F(0),F(1,2));B=(F(-5,2),F(1),F(-27,2),F(5))
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(x):
 a,b,c,d=x
 return d,-b,-c,a
def tr(x):return x[0]+x[3]
def det(x):return x[0]*x[3]-x[1]*x[2]
def conj(c,x):return mul(mul(c,x),inv(c))
def z(x,y):
 return (tr(mul(x,y))/2-tr(x)*tr(y)/4)/F(9,16)
for x in (A,B,mul(A,B)):
 ck(det(x)==1);ck(abs(tr(x))==F(5,2));ck(mul(x,inv(x))==I)
C=mul(B,A)
ck(z(A,B)==-5)
ck(z(A,conj(C,B))==-F(145,2))
for x in (F(2,9),F(1,3)):
 ck((B[0]*x+B[1])/(B[2]*x+B[3])==x)
ck((F(5,4)+F(5,4)**2)/F(3,4)**2==5)
prev,u=F(0),F(1);bn=B
def pmul(x,y):return tuple(x[yj] for yj in y)
pid=(0,1,2);s=(1,0,2);t=(0,2,1)
def pinv(x):return tuple(x.index(i) for i in range(3))
def ch(x):return sum(i==j for i,j in enumerate(x))-1
ck(ch(pmul(s,t))==-1)
c=pmul(t,s)
ck(ch(pmul(s,pmul(pmul(c,t),pinv(c))))==2)
tp=t
for n in range(1,151):
 ck(u==(F(2)**n-F(1,2)**n)/F(3,2))
 ck(det(bn)==1)
 ck(bn==tuple(u*b-prev*a for a,b in zip(I,B)))
 zz=z(A,conj(bn,A));ck(zz==1-27*u*u);ck(zz<-1)
 ck(ch(pmul(s,pmul(pmul(tp,s),pinv(tp))))==(2 if n%2==0 else -1))
 prev,u=u,F(5,2)*u-prev;bn=mul(bn,B);tp=pmul(tp,t)
# Axis formula from endpoints; crossing vs disjoint and shared boundary.
for a,b in product(range(-30,31),repeat=2):
 if a==b:continue
 x,y=F(a),F(b);zz=(x+y)/(x-y)
 ck((abs(zz)>1)==(a*b>0))
 ck((abs(zz)<1)==(a*b<0))
 ck((abs(zz)==1)==(a*b==0))
 ck(zz*zz-1==4*x*y/(x-y)**2)
# Fricke trace identity for rational matrices in the actual pants group.
mats=[I,A,B,inv(A),inv(B),mul(A,B),mul(B,A)]
for n in range(1,5):
 mats.extend(mul(x,A) for x in mats[:7])
for x,y in product(mats,repeat=2):
 a,b,c=tr(x),tr(y),tr(mul(x,y))
 cm=mul(mul(mul(x,y),inv(x)),inv(y));ck(tr(cm)==a*a+b*b+c*c-a*b*c-2)
print(f"Closed genus-two exact incidence and matrix geometry: {checks} exact supporting checks")
