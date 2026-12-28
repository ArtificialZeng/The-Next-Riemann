from collections import Counter
from itertools import product, permutations, combinations
from fractions import Fraction as Q
from math import comb, prod

def verify_quaternionic_heat():
 checks=0
 def ck(x):
  nonlocal checks
  assert x
  checks+=1
 def add(p,q):
  r=[Q(0)]*max(len(p),len(q))
  for i,v in enumerate(p):r[i]+=v
  for i,v in enumerate(q):r[i]+=v
  while r and not r[-1]:r.pop()
  return r
 def mulf(p,c):
  return add([v*c for v in p],[0]+p)
 def shift(p,a):
  return [sum(p[j]*comb(j,k)*a**(j-k) for j in range(k,len(p))) for k in range(len(p))]
 def gam(a,n):
  a=a[:]; ans=[]
  for j in range(n//2+1):
   b=a[j];ans.append(b)
   for k in range(n-2*j+1): a[j+k]-=b*comb(n-2*j,k)
  ck(not any(a))
  return ans
 ber=[Q(1)]
 for i in range(1,24):ber.append(-sum(comb(i+1,k)*ber[k] for k in range(i))/(i+1))
 for m,expected in ((3,17),(4,33),(5,57)):
  n=4*m
  weights=[(0,)*m]*2+[(2,)+(0,)*(m-1),(-2,)+(0,)*(m-1)]+[(a,)+tuple(b if j==i else 0 for j in range(m-1)) for i in range(m-1) for a,b in product([-1,1],repeat=2)]
  ck(len(weights)==n)
  counts=Counter({((0,)*m,0):1})
  for w in weights:
   counts.update({(tuple(x+y for x,y in zip(u,w)),p+1):v for (u,p),v in counts.items()})
  dom=sorted({w for w,p in counts if w[0]>=0 and tuple(sorted(w[1:],reverse=True))==w[1:] and w[-1]>=0})
  rho=tuple([1]+list(range(m-1,0,-1)))
  den=[]
  for perm in permutations(range(1,m)):
   parity=(-1)**sum(i>j for k,i in enumerate(perm) for j in perm[k+1:])
   for signs in product([-1,1],repeat=m):
    v=tuple(signs[j]*rho[i] for j,i in enumerate((0,)+perm))
    den.append((tuple(rho[j]-v[j] for j in range(m)),parity*prod(signs)))
  rows=[]
  dimensions=[0]*(n+1)
  for label in dom:
   a=[sum(s*counts[tuple(label[j]+h[j] for j in range(m)),p] for h,s in den) for p in range(n+1)]
   if not any(a):continue
   ck(all(v>=0 for v in a))
   ck(a==a[::-1])
   b=Q(label[0]+1,2);v=[x+y for x,y in zip(label[1:],rho[1:])]
   f=(sum(i*i for i in range(1,m+2))-2*b*b-sum(x*x for x in v))/2
   ck(f>0)
   d=(label[0]+1)*prod(Q(x,y) for x,y in zip(v,rho[1:]))*prod(Q(v[i]**2-v[j]**2,rho[i+1]**2-rho[j+1]**2) for i in range(m-1) for j in range(i+1,m-1))
   ck(d.denominator==1 and d>0)
   for i,x in enumerate(a):dimensions[i]+=d*x
   p=[d]
   for q in [b*b]+[(b+sign*x)**2 for sign in [-1,1] for x in v]:p=mulf(p,q)
   ck(len(p)==2*m and all(x>=0 for x in p))
   rows.append((label,gam(a,n),f,p))
  ck(dimensions==[comb(n,i) for i in range(n+1)])
  ck(len(rows)==expected)
  ck(all(g[-1]==0 for l,g,f,p in rows))
  jp=[abs(ber[2*k+2])/(k+1) for k in range(2*m)]
  jm=[(1-Q(1,2**(2*k+1)))*x for k,x in enumerate(jp)]
  for j in range(2*m):
   terms=[(l,g[j],f,p) for l,g,f,p in rows if g[j]]
   cuts=sorted({f for l,g,f,p in terms})
   L=sum((g*sum(x*y for x,y in zip(p,jm)) if l[0]%2==0 and g>0 else -g*sum(x*y for x,y in zip(p,jp)) if l[0]%2 and g<0 else 0) for l,g,f,p in terms)
   badcut=min([f for l,g,f,p in terms if g<0],default=None)
   baseline=Q(0)
   for i,f in enumerate(cuts):
    a=[]
    for l,g,h,p in terms:
     if h<=f:a=add(a,[g*x for x in shift(p,f-h)])
    ck(bool(a))
    if f==badcut: ck(baseline>7*L)
    if i+1<len(cuts):
     h=cuts[i+1]-f
     loss=-sum(x*h**k for k,x in enumerate(a) if x<0)
     if loss: ck(10*a[0]>63*loss)
     else:ck(all(x>=0 for x in a))
     baseline+=sum(x*h**(k+1)/(k+1) for k,x in enumerate(a))
    else:ck(all(x>=0 for x in a))
 weights=[0]*3+[1,1,2,2,3,3]
 out=Counter()
 for s in product([0,1],repeat=9):
  c=0
  for a,b in zip(s,weights):
   if a:c^=b
  out[c,sum(s)]+=1
 for c in range(4):
  ck(gam([out[c,j] for j in range(10)],9)==([1,-6,12,0,0] if c==0 else [0,2,-4,0,0]))
 for S in [{0,1},{0,2},{0,3}]:
  ck(sum(len(S.intersection(T))%2 for T in combinations(range(4),2))==4)
 return checks

def verify_cayley_heat():
 checks=0
 def ck(x):
  nonlocal checks
  assert x
  checks+=1
 def add(p,q):
  r=[Q(0)]*max(len(p),len(q))
  for i,v in enumerate(p):r[i]+=v
  for i,v in enumerate(q):r[i]+=v
  while r and not r[-1]:r.pop()
  return r
 def mulf(p,c):return add([v*c for v in p],[0]+p)
 def shift(p,a):return [sum(p[j]*comb(j,k)*a**(j-k) for j in range(k,len(p))) for k in range(len(p))]
 def gam(a,n):
  a=a[:];ans=[]
  for j in range(n//2+1):
   b=a[j];ans.append(b)
   for k in range(n-2*j+1):a[j+k]-=b*comb(n-2*j,k)
  ck(not any(a))
  return ans
 weights=[(0,0,0)]*2+[(s*2*(i==0),s*2*(i==1),s*2*(i==2)) for i in range(3) for s in [-1,1]]+list(product([-1,1],repeat=3))
 ck(len(weights)==16)
 counts=Counter({((0,0,0),0):1})
 for w in weights:counts.update({(tuple(x+y for x,y in zip(u,w)),p+1):v for (u,p),v in counts.items()})
 dom=sorted({w for w,p in counts if w[0]>=w[1]>=w[2]>=0})
 rho=(5,3,1);den=[]
 for perm in permutations(range(3)):
  parity=(-1)**sum(i>j for k,i in enumerate(perm) for j in perm[k+1:])
  for signs in product([-1,1],repeat=3):
   v=tuple(signs[j]*rho[i] for j,i in enumerate(perm))
   den.append((tuple(rho[j]-v[j] for j in range(3)),parity*prod(signs)))
 rows=[];dims=[0]*17
 for label in dom:
  a=[sum(s*counts[tuple(label[j]+h[j] for j in range(3)),p] for h,s in den) for p in range(17)]
  if not any(a):continue
  ck(all(v>=0 for v in a));ck(a==a[::-1])
  ck(len({x%2 for x in label})==1)
  v=[Q(x+y,2) for x,y in zip(label,rho)]
  f=39-sum(x*x for x in v);ck(f>0)
  d=prod(Q(2*x,y) for x,y in zip(v,rho))*prod(Q(4*(v[i]**2-v[j]**2),rho[i]**2-rho[j]**2) for i in range(3) for j in range(i+1,3))
  ck(d>0 and d.denominator==1)
  for i,x in enumerate(a):dims[i]+=d*x
  p=[d]
  for q in [x*x for x in v]+[(v[0]+a*v[1]+b*v[2])**2 for a,b in product([-1,1],repeat=2)]:p=mulf(p,q)
  ck(len(p)==8 and all(x>=0 for x in p))
  rows.append((label,gam(a,16),f,p))
 ck(dims==[comb(16,j) for j in range(17)])
 ck(all(g[-1]==0 for l,g,f,p in rows))
 ck(len(rows)==20)
 ber=[Q(1)]
 for i in range(1,24):ber.append(-sum(comb(i+1,k)*ber[k] for k in range(i))/(i+1))
 jp=[abs(ber[2*k+2])/(k+1) for k in range(8)]
 jm=[(1-Q(1,2**(2*k+1)))*x for k,x in enumerate(jp)]
 for j in range(8):
  terms=[(l,g[j],f,p) for l,g,f,p in rows if g[j]]
  cuts=sorted({f for l,g,f,p in terms})
  L=sum((g*sum(x*y for x,y in zip(p,jm)) if l[0]%2==0 and g>0 else -g*sum(x*y for x,y in zip(p,jp)) if l[0]%2 and g<0 else 0) for l,g,f,p in terms)
  badcut=min([f for l,g,f,p in terms if g<0],default=None)
  baseline=Q(0)
  for i,f in enumerate(cuts):
   a=[]
   for l,g,h,p in terms:
    if h<=f:a=add(a,[g*x for x in shift(p,f-h)])
   ck(bool(a))
   if f==badcut:ck(3*baseline>20*L)
   if i+1<len(cuts):
    h=cuts[i+1]-f
    loss=-sum(x*h**k for k,x in enumerate(a) if x<0)
    if loss:ck(10*a[0]>57*loss)
    else:ck(all(x>=0 for x in a))
    baseline+=sum(x*h**(k+1)/(k+1) for k,x in enumerate(a))
   else:ck(all(x>=0 for x in a))
 return checks

if __name__=='__main__':
 print(verify_quaternionic_heat()+verify_cayley_heat())
