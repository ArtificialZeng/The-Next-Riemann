from itertools import product
from math import isqrt
from fractions import Fraction as Q
from gluing_verify import det, mm, tr

def verify():
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    N=96
    def mul(a,b):
        c=[0]*(N+1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b[:N+1-i]):
                    if y:c[i+j]+=x*y
        return c
    def pw(a,n):
        t=[1]+[0]*N
        for _ in range(n):t=mul(t,a)
        return t
    A,B,C=[0]*(N+1),[0]*(N+1),[0]*(N+1)
    for j in range(-N,N+1):
        i=4*j*j
        if i<=N:A[i]+=1;B[i]+=(-1 if j%2 else 1)
        i=(2*j+1)**2
        if i<=N:C[i]+=1
    A4,B4,C4=(pw(x,4) for x in (A,B,C));A8,B8,C8=(mul(x,x) for x in (A4,B4,C4))
    for i in range(N+1):ck(A4[i]==B4[i]+C4[i])
    E8=[(A8[i]+B8[i]+C8[i])//2 for i in range(N+1)]
    for i in range(N+1):ck(2*E8[i]==A8[i]+B8[i]+C8[i])
    BC=mul(B4,C4);delta={}
    for i,j in product(range(N+1),repeat=2):
        d2=A8[i]*A8[j]+B8[i]*B8[j]+C8[i]*C8[j]
        ck(d2%2==0);delta[i,j]=E8[i]*E8[j]-d2//2
        ck(2*delta[i,j]==B8[i]*C8[j]+C8[i]*B8[j]-2*BC[i]*BC[j])
    for k in range(N+1):
        ck(sum(delta[i,k-i] for i in range(k+1))==0)
        ck(sum(i*delta[i,k-i] for i in range(k+1))==0)
    ck(delta[8,0]==128);ck(delta[0,8]==128);ck(delta[4,4]==-256);ck(E8[8]==240)
    def rootsD(n):
        for i in range(n):
            for j in range(i):
                for a,b in product((-2,2),repeat=2):
                    r=[0]*n;r[i]=a;r[j]=b;yield tuple(r)
    RD=list(rootsD(8));RE=RD+[r for r in product((-1,1),repeat=8) if sum(x==-1 for x in r)%2==0]
    ck(len(RE)==240);ck(len(RD)==112)
    RD16=list(rootsD(16));RE16=[r+(0,)*8 for r in RE]+[(0,)*8+r for r in RE]
    for roots in (RD16,RE16):
        ck(len(roots)==480)
        for i,j in product(range(16),repeat=2):ck(sum(r[i]*r[j] for r in roots)==240*(i==j))
    for roots,expected in ((RD16,{0:112,4:256,8:112}),(RE16,{0:240,8:240})):
        counts={}
        for r in roots:
            k=sum(x*x for x in r[:8]);counts[k]=counts.get(k,0)+1
        ck(counts==expected)
    def sc(c,A):return [[c*x for x in row] for row in A]
    def kron(A,B):
        return [[A[i][j]*B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))] for i in range(len(A)) for k in range(len(B))]
    def quad(A,v,w):return sum(v[i]*A[i][j]*w[j] for i in range(len(v)) for j in range(len(w)))
    G=[[22,24],[24,44]];S=[[0,2],[1,0]];U=[[0,3],[1,0]];I=[[1,0],[0,1]]
    ck(det(G)==392);ck(mm(G,S)==mm(tr(S),G));ck(mm(S,S)==sc(2,I))
    v=(-1,1);ck(quad(G,v,v)==18);ck(quad(mm(G,S),v,v)==-16)
    for a,b in product(range(-30,31),repeat=2):
        q=quad(G,(a,b),(a,b))
        ck(q==22*Q(11*a+12*b,11)**2+Q(196,11)*b*b)
        if a or b:ck(q>=18 and (q==18)==((a,b) in [(1,-1),(-1,1)]))
    H=kron([[2,0],[0,6]],G);M1=kron(I,S);M2=kron(U,I);I4=kron(I,I)
    ck(det(H)==144*392**2);ck(mm(M1,M2)==mm(M2,M1))
    ck(mm(H,M1)==mm(tr(M1),H));ck(mm(H,M2)==mm(tr(M2),H))
    ck(mm(M1,M1)==sc(2,I4));ck(mm(M2,M2)==sc(3,I4))
    v=(1,-1,0,0);ck(quad(H,v,v)==36);ck(quad(mm(H,M1),v,v)==-32);ck(quad(mm(H,M2),v,v)==0);ck(quad(mm(H,mm(M1,M2)),v,v)==0)
    for w in product(range(-5,6),repeat=4):
        if any(w):
            q=quad(H,w,w);ck(q>=36 and (q==36)==(w in [v,tuple(-x for x in v)]))
    for A in range(2,13):
        for B in range(A+1,A+8):
            G4=sc(4,[[1,0,0,0],[0,A,0,0],[0,0,B,A],[0,0,A,A*B]])
            X=[[0,A,0,0],[1,0,0,0],[0,0,0,A],[0,0,1,0]]
            Y=[[0,0,B,A],[0,0,1,B],[1,0,0,0],[0,1,0,0]]
            ck(mm(X,Y)==mm(Y,X));ck(mm(G4,X)==mm(tr(X),G4));ck(mm(G4,Y)==mm(tr(Y),G4))
            ck(mm(X,X)==sc(A,I4));ck(mm(Y,Y)==[[B*I4[i][j]+X[i][j] for j in range(4)] for i in range(4)])
            ck(det(G4)==256*A*A*(B*B-A));ck(Q(A*(B*B-A),B)>B)
            R=isqrt(B)+2
            exact={(a,b,0,0) for a,b in product(range(-R,R+1),repeat=2) if a*a+A*b*b==B}|{(0,0,1,0),(0,0,-1,0)}
            got={(a,b,c,d) for a,b,c,d in product(range(-R,R+1),repeat=4) if a*a+A*b*b+B*c*c+2*A*c*d+A*B*d*d==B}
            ck(got==exact);ck(sum(2*a*b+(1 if c else 0) for a,b,c,d in exact)==2)
            ck(sum(a*a+A*b*b+(B if c else 0) for a,b,c,d in exact)==B*len(exact))
    ck(isqrt(22)**2<22<(isqrt(22)+1)**2)
    for w,v in product(range(-50,51),repeat=2):
        total=22*w*w+4*w*v+18*v*v;ck(total-(20*w*w+16*v*v)==2*(w+v)**2)
        if w and v:ck(total>=36)
    def add(x,y):return x[0]+y[0],x[1]+y[1]
    def multiply(x,y):return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    pp=(Q(1,2),Q(-2,9));pm=(Q(1,2),Q(2,9))
    ck(add(pp,pm)==(1,0))
    for p in range(3,200):
        if any(p%i==0 for i in range(2,p)):continue
        mu=Q(-2,p-1)
        mean1=add(multiply(pp,(mu,1)),multiply(pm,(mu,-1)))
        mean2=add(multiply(pp,(mu,-1)),multiply(pm,(mu,1)))
        ck(mean1==(mu-Q(8,9),0));ck(mean2==(mu+Q(8,9),0));ck(mean2[0]-mean1[0]==Q(16,9))
    return count
