from itertools import product
def verify():
 c=0
 def ck(ok):
  nonlocal c
  assert ok
  c+=1
 zero=(0,0);one=(1,0)
 def ga(a,b):return a[0]+b[0],a[1]+b[1]
 def neg(a):return -a[0],-a[1]
 def gm(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
 def sc(k,a):return k*a[0],k*a[1]
 def abs2(a):return a[0]*a[0]+a[1]*a[1]
 E=(one,zero,zero,zero);I=(zero,one,zero,zero);J=(zero,zero,one,zero);K=(zero,zero,zero,one)
 def qm(x,y,A,B,mod=None):
  z=[zero]*4
  for i,j in product(range(4),repeat=2):
   coef=(-1 if (i&2 and j&1) else 1)*(A if i&j&1 else 1)*(B if i&j&2 else 1)
   z[i^j]=ga(z[i^j],sc(coef,gm(x[i],y[j])))
  if mod:z=[(a%mod,b%mod) for a,b in z]
  return tuple(z)
 def qadd(x,y):return tuple(ga(a,b) for a,b in zip(x,y))
 def qsc(k,x):return tuple(sc(k,a) for a in x)
 def conj(x):return (x[0],)+tuple(neg(a) for a in x[1:])
 def norm(x,A,B):
  z=zero
  for k,a in zip((1,-A,-B,A*B),x):z=ga(z,sc(k,gm(a,a)))
  return z
 def trace(x):return sc(2,x[0])
 def qp(x,e,A,B,mod=None):
  z=E
  for _ in range(e):z=qm(z,x,A,B,mod)
  return z
 def red(x,m):return tuple((a%m,b%m) for a,b in x)
 def real(*x):return tuple((a,0) for a in x)
 for a,b in product(range(3),repeat=2):ck(((a*a-2*b*b)%3==0)==(a==b==0))
 for a,b in product(range(5),repeat=2):ck(((a*a-2*b*b)%5==0)==(a==b==0))
 for A,B in ((2,3),(2,5)):
  basis=[E,I,J,K]
  ck(qm(I,I,A,B)==qsc(A,E));ck(qm(J,J,A,B)==qsc(B,E));ck(qm(I,J,A,B)==K);ck(qm(J,I,A,B)==qsc(-1,K));ck(qm(K,K,A,B)==qsc(-A*B,E))
  for x,y,z in product(basis,repeat=3):ck(qm(qm(x,y,A,B),z,A,B)==qm(x,qm(y,z,A,B),A,B))
  coeff=[(a,b) for a,b in product(range(-1,2),repeat=2)]
  for x in product(coeff,repeat=4):
   n=norm(x,A,B);prodx=qm(x,conj(x),A,B);ck(prodx==(n,zero,zero,zero))
  v=(one,one,(0,1),(-1,1))
  for x in product(coeff,repeat=4):ck(norm(qm(x,v,A,B),A,B)==gm(norm(x,A,B),norm(v,A,B)))
 A,B=2,3;g=real(3,2,0,0);h=real(2,0,1,0)
 g2=qp(g,2,A,B);h3=qp(h,3,A,B)
 ck(g2==real(17,12,0,0));ck(h3==real(26,0,15,0))
 negE=red(qsc(-1,E),3);ck(red(g2,3)==red(h3,3)==negE);ck(red(qsc(-1,g2),3)==red(qsc(-1,h3),3)==E)
 for j in (1,2):
  z=qp(h,j,A,B,3);ck(z[0]!=zero and z[2]!=zero)
 for m in (1,3,5):
  c0=qm(qp(h,3*m,A,B),g2,A,B);ck(red(c0,3)==E);ck(norm(c0,A,B)==one)
  v=qm(qm(c0,J,A,B),conj(c0),A,B);hm=qp(h,3*m,A,B);e=-4*B*17*12*hm[0][0]*hm[2][0]
  ck(v[1]==(e,0));ck(v[0]==zero)
 ck(4*17*12*26*15==318240)
 for x in product(range(-9,10),repeat=4):
  z=real(*x)
  if norm(z,A,B)!=one:continue
  S=sum(k*a*a for k,a in zip((1,2,3,6),x));ck(S==1+4*x[1]**2+6*x[2]**2);ck(qm(z,conj(z),A,B)==E)
 A,B=2,5;u=((2,2),(1,2),(1,0),zero)
 ck(norm(u,A,B)==one);ck(trace(u)==(4,4));ck(sum(k*abs2(a) for k,a in zip((1,2,5,10),u))==23)
 t=trace(u);t2=gm(t,t);ck(t2==(0,32));ck(abs2(t)==32);ck(abs2(ga(t2,(-4,0)))==16*65)
 u5=qp(u,5,A,B);ck(u5==((-1718,-2358),(-831,-2142),(-1023,-96),zero));ck(red(u5,3)==E);ck(norm(u5,A,B)==one)
 for j in range(1,5):ck(red(qp(u,j,A,B),3) not in (E,negE))
 g0=real(3,2,0,0);h0=real(9,0,4,0)
 ck(norm(g0,A,B)==norm(h0,A,B)==one);ck(red(qp(g0,4,A,B),3)==red(qp(h0,4,A,B),3)==E)
 v=qm(qm(u5,J,A,B),conj(u5),A,B);ck(v==(zero,(-6444810,-22710420),(-15590411,14240016),(-7246356,11278908)));ck(qm(v,v,A,B)==qsc(B,E));ck(trace(qm(I,v,A,B))==sc(2*A,v[1]))
 for b in (3,5):
  a=2;u0=I
  for c0 in (real(3,2,0,0),real(1,0,0,0)):
   ck(norm(c0,a,b)==one)
   v=qm(qm(c0,J,a,b),conj(c0),a,b);S=qm(u0,v,a,b);T=qm(v,u0,a,b);K0=qadd(S,T)
   ck(K0==(trace(S),zero,zero,zero));D=qadd(S,qsc(-1,T));ck(qm(D,u0,a,b)==qsc(-1,qm(u0,D,a,b)));ck(qm(D,v,a,b)==qsc(-1,qm(v,D,a,b)))
   rhs=ga(gm(trace(S),trace(S)),(-4*a*b,0));ck(qm(D,D,a,b)==(rhs,zero,zero,zero))
 return c
print(f"Quaternion-geodesic arithmetic: {verify()} exact supporting checks")
