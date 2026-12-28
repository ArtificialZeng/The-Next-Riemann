from fractions import Fraction as F
from itertools import product, combinations
from math import factorial as fac

def run():
 n=0
 def ck(v):
  nonlocal n
  assert v;n+=1
 def circle(i,j):
  if i%2 or j%2:return F(0)
  a,b=i//2,j//2
  return F(fac(2*a)*fac(2*b),4**(a+b)*fac(a)*fac(b)*fac(a+b))
 def moment(k,t):
  a,b,c=k
  if b%2 or c%2:return F(0)
  return (-t)**a*(t*(1-t))**((b+c)//2)*circle(b,c)
 for den in range(2,24):
  for num in range(1,den):
   t=F(num,den)
   for a,b,c in product(range(5),repeat=3):
    d=a+b+c
    if d>4:continue
    seq=[0]*a+[1]*b+[2]*c
    val=F(0)
    for j in range(0,d+1,2):
     for ix in combinations(range(d),j):
      if any(seq[k]!=0 for k in range(d) if k not in ix):continue
      inds=[seq[k] for k in ix]
      if any(x==0 for x in inds):continue
      val+=(-t)**(d-j)*(t*(1-t))**(j//2)*circle(inds.count(1),inds.count(2))
    ck(val==moment((a,b,c),t))
   ck(moment((0,4,0),t)*2==F(3,4)*t*t*(1-t)**2)
   ck(moment((2,0,0),t)+moment((0,2,0),t)+moment((0,0,2),t)==t)
   ck(sum(moment(k,t)*m for k,m in [((4,0,0),1),((0,4,0),1),((0,0,4),1),((2,2,0),2),((2,0,2),2),((0,2,2),2)])==t*t)
 for a,b,c in product(range(1,18),repeat=3):
  ls=list(map(F,(a,b,c)));T=sum(ls);I=sum(1/l for l in ls)
  D=2*sum((ls[i]-ls[j])**2/(ls[i]*ls[j]) for i,j in [(0,1),(0,2),(1,2)])
  ck(D==2*(T*I-9));ck(D>=0);ck((D==0)==(a==b==c))
  cov=[4*T-12*l for l in ls];ck(sum(cov)==0)
  J=-sum(d/l**2 for d,l in zip(cov,ls));ck(J==12*I-4*T*sum(1/l**2 for l in ls));ck(J<=0)
 for s in range(1,13):
  gamma=-F(s,4)
  for beta_num in range(-s+1,9):
   beta=F(beta_num,4);u=(max(F(0),-beta)-gamma)/2
   for M in [F(3),F(11),F(30)]:
    ck(u>0 and u+beta>0 and u+gamma<0);ck(gamma+2-M<0);ck(u-M<0)
 for den in range(2,50):
  T=F(1,den)
  for j in range(2,8):
   eps=T/j
   v=T-T*T+T**3/3-(eps-eps*eps+eps**3/3)
   ck(v>0);ck(v<=T-eps)
 return n
if __name__=='__main__':print(run())
