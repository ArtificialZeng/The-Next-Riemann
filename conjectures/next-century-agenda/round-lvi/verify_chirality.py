from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
def run():
 checks=0
 def ck(x):
    nonlocal checks
    assert x;checks+=1
 def star(I,n):
    J=tuple(i for i in range(n) if i not in I)
    return J,(-1)**sum(i-j for j,i in enumerate(I))
 for n in (4,8,12,16):
    m=n//2
    for I in combinations(range(n),m):
        J,s=star(I,n);K,t=star(J,n)
        ck(K==I and s*t==1)
        ck((0 in I)!=(0 in J))
        ck(s*((1 if 0 in J else -1)+(1 if 0 in I else -1))==0)
    ck(comb(n,m)%2==0)
 def gamma(B):
    n=len(B)-1;a=list(B);out=[]
    for j in range(n//2+1):
        c=a[j];out.append(c)
        for k in range(n-2*j+1):a[j+k]-=c*comb(n-2*j,k)
    ck(not any(a));return out
 def expand(G,n):
    a=[0]*(n+1)
    for j,c in enumerate(G):
        for k in range(n-2*j+1):a[j+k]+=c*comb(n-2*j,k)
    return a
 def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
 def split(B,s):
    a=[Q(x,2) for x in B];b=a[:];m=(len(B)-1)//2
    a[m]+=s/2;b[m]-=s/2;return a,b
 for n in (4,8,12,16):
    m=n//2
    for g0,g1 in product(range(1,5),repeat=2):
        G=[g0]+[g1]*(m-1)+[Q(g0+g1)]
        B=expand(G,n);chi=sum(v*(-1)**i for i,v in enumerate(B));ck(chi==G[-1])
        for sigma in (-chi,-chi/2,Q(0),chi/2,chi):
            Bp,Bm=split(B,sigma);gp,gm=gamma(Bp),gamma(Bm)
            ck(gp[:-1]==gm[:-1]==[Q(x,2) for x in G[:-1]])
            ck(gp[-1]==(chi+sigma)/2 and gm[-1]==(chi-sigma)/2)
            ck(all(x>=0 for x in gp+gm))
 for n1,n2 in product((2,3,4,5,6,8),repeat=2):
    g1=list(range(1,n1//2+2));g2=list(range(2,n2//2+3))
    B=conv(expand(g1,n1),expand(g2,n2));g=gamma(B);target=conv(g1,g2);target += [0]*(len(g)-len(target));ck(g==target)
    if n1%4==n2%4==0:
      a,b=expand(g1,n1),expand(g2,n2)
      for s,u in product((-1,0,1),repeat=2):
        x,y=split(a,Q(s));p,q=split(b,Q(u));cp,cm=split(B,Q(s*u))
        ck(cp==[i+j for i,j in zip(conv(x,p),conv(y,q))])
        ck(cm==[i+j for i,j in zip(conv(x,q),conv(y,p))])
 def ring_data(d,m):
    return d*m,m+1,int(d*m%4==0 and m%2==0)
 models=([(4,2,0)]+[ring_data(2,2*m) for m in range(1,26)]+[ring_data(4,m) for m in range(1,11)]+[ring_data(8,2)])
 for n,c,s in models:
    ck(c>0 and 0<=s<=c)
    if n%4==0:
        ck(Q(c+s,2)+Q(c-s,2)==c and Q(c+s,2)-Q(c-s,2)==s)
        ck(s==0 or Q(s,c)<=Q(1,3))
 for a,b,c in product(models[:6],repeat=3):
    n=a[0]+b[0]+c[0];C=a[1]*b[1]*c[1];S=a[2]*b[2]*c[2]
    if n%4==0:
        ck(Q(S,C)<=Q(1,27));ck(Q(S,C)==Q(a[2],a[1])*Q(b[2],b[1])*Q(c[2],c[1]))
 a=[1,-1,1];b=conv(a,a)
 ck([sum(a[:i+1]) for i in range(3)]==[1,0,1])
 ck([sum(b[:i+1]) for i in range(5)]==[1,-1,2,0,1])
 return checks
if __name__=='__main__':print(run())
