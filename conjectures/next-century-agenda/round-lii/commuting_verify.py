from itertools import product, combinations
from fractions import Fraction as F
from math import isqrt, prod
def verify():
    checks=0
    def ck(x):
        nonlocal checks
        assert x
        checks+=1
    def mat(n,fn):return tuple(tuple(fn(i,j) for j in range(n)) for i in range(n))
    def eye(n,k=1):return mat(n,lambda i,j:k*int(i==j))
    def tr(A):return sum(A[i][i] for i in range(len(A)))
    def trans(A):return tuple(zip(*A))
    def mm(A,B):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
    def sc(k,A):return tuple(tuple(k*x for x in row) for row in A)
    def add(*M):return mat(len(M[0]),lambda i,j:sum(A[i][j] for A in M))
    def kron(A,B):
        n,m=len(A),len(B)
        return mat(n*m,lambda i,j:A[i//m][j//m]*B[i%m][j%m])
    def diag(*M):
        n=sum(map(len,M));A=[[0]*n for _ in range(n)];k=0
        for B in M:
            for i,j in product(range(len(B)),repeat=2):A[k+i][k+j]=B[i][j]
            k+=len(B)
        return tuple(map(tuple,A))
    def qm(a,b):
        w,x,y,z=a;v,r,s,t=b
        return (w*v-x*r-y*s-z*t,w*r+x*v+y*t-z*s,w*s-x*t+y*v+z*r,w*t+x*s-y*r+z*v)
    units=eye(4)
    def left(v):return trans(tuple(qm(v,x) for x in units))
    def right(v):return trans(tuple(qm(x,v) for x in units))
    def T(u,v,k=1):return sc(k,mm(left((0,)+u),right((0,)+v)))
    def check_tuple(A,aa,integral=False):
        n=len(A[0])
        for M,a in zip(A,aa):
            ck(M==trans(M));ck(mm(M,M)==eye(n,a));ck(tr(M)==0)
            if integral:ck(all(F(x).denominator==1 for r in M for x in r))
        for M,N in combinations(A,2):ck(mm(M,N)==mm(N,M))
        for bits in product([0,1],repeat=len(A)):
            P=eye(n)
            for b,M in zip(bits,A):
                if b:P=mm(P,M)
            ck(tr(P)==(0 if any(bits) else n))
    X=((0,1),(1,0)); Z=((1,0),(0,-1));I=eye(2)
    S=[kron(kron(U,V),W) for U,V,W in [(X,Z,I),(X,X,Z),(X,X,X),(Z,I,I)]]
    for s in S: ck(s==trans(s));ck(mm(s,s)==eye(8));ck(tr(s)==0)
    for s,t in combinations(S,2):ck(mm(s,t)==sc(-1,mm(t,s)))
    for co in product(range(-2,3),repeat=4):
        M=add(*(sc(c,s) for c,s in zip(co,S)));ck(mm(M,M)==eye(8,sum(c*c for c in co)))
    check_tuple([((1,1,1,0),(1,-1,0,1),(1,0,-1,-1),(0,1,-1,1))],[3],True)
    def three(a):
        for x in range(isqrt(a)+1):
            for y in range(isqrt(a-x*x)+1):
                z=isqrt(a-x*x-y*y)
                if x*x+y*y+z*z==a:return (x,y,z)
    def single(a):
        v=three(a)
        if v:return T((1,0,0),v)
        k=1;b=a
        while b%4==0:b//=4;k*=2
        assert b%8==7
        v=three(2*b)
        v=tuple(x for x in v if x%2)+tuple(x for x in v if not x%2)
        assert len(v)==3 and v[0]%2 and v[1]%2 and not v[2]%2
        return T((1,1,0),v,F(k,2))
    for a in range(1,513):
        M=single(a);ck(M==trans(M));ck(mm(M,M)==eye(4,a));ck(tr(M)==0)
        ck(all(F(x).denominator==1 for r in M for x in r))
    pure=units[1:];B=[mm(left(u),right(v)) for u in pure for v in pure]
    for i,j in product(range(9),repeat=2):ck(tr(mm(B[i],B[j]))==4*int(i==j))
    for b in B:ck(b==trans(b));ck(tr(b)==0)
    for c in product((-1,0,1),repeat=9):
        M=add(*(sc(x,b) for x,b in zip(c,B)))
        scalar=mm(M,M)==eye(4,sum(x*x for x in c))
        rank1=all(c[3*i+k]*c[3*j+l]==c[3*i+l]*c[3*j+k] for i,j in combinations(range(3),2) for k,l in combinations(range(3),2))
        ck(scalar==rank1)
    def roots(a):
        R=[r for r in product(range(-isqrt(a),isqrt(a)+1),repeat=4) if sum(x*x for x in r)==a]
        def rec(rows):
            i=len(rows)
            if i==4:
                if tr(rows)==0:yield tuple(rows)
                return
            prefix=tuple(rows[k][i] for k in range(i))
            for r in R:
                if r[:i]==prefix and all(sum(x*y for x,y in zip(r,s))==0 for s in rows):yield from rec(rows+[r])
        return tuple(rec([]))
    R2,R7=roots(2),roots(7);ck(len(R2)==72);ck(len(R7)==192)
    for A in R2:
        for B in R7:ck(mm(A,B)!=mm(B,A))
    H=((1,1),(1,-1));check_tuple([kron(H,eye(4)),kron(eye(2),single(7))],[2,7],True)
    A=T((0,1,-3),(0,1,-2),F(1,5));B=T((5,-3,-1),(0,2,1),F(1,5))
    check_tuple([A,B],[2,7]);check_tuple([sc(5,A),sc(5,B)],[50,175],True)
    B0=((-1,-1,-1,0),(-1,1,0,-1),(-1,0,1,1),(0,-1,1,-1))
    C=((-2,0,-1,-1,-1,0,0,0),(0,-2,-1,1,0,-1,0,0),(-1,-1,2,0,0,0,-1,0),(-1,1,0,2,0,0,0,-1),(-1,0,0,0,2,0,1,1),(0,-1,0,0,0,2,1,-1),(0,0,-1,0,1,1,-2,0),(0,0,0,-1,1,-1,0,-2))
    check_tuple([diag(H,H,H,H),diag(B0,B0),C],[2,3,7],True)
    check_tuple([kron(diag(H,H),eye(2)),kron(B0,eye(2)),kron(eye(4),((1,2),(2,-1)))],[2,3,5],True)
    def vp(a,p):
        r=0
        while a%p==0:r+=1;a//=p
        return r,a
    def hil(a,b,p):
        if p==0:return -1 if a<0 and b<0 else 1
        r,u=vp(a,p);s,v=vp(b,p)
        if p==2:e=(u-1)*(v-1)//4 + r*(v*v-1)//8+s*(u*u-1)//8
        else:e=r*s*((p-1)//2)+s*int(pow(u%p,(p-1)//2,p)==p-1)+r*int(pow(v%p,(p-1)//2,p)==p-1)
        return (-1)**(e%2)
    places=(0,2,3,5,7,11,13,17,19,23,29,31)
    def hasse(q,p):return prod(hil(a,b,p) for a,b in combinations(q,2))
    def qd(aa):
        q=[1]
        for a in aa:q+=[a*x for x in q]
        return q
    for a,b in product(range(2,16),repeat=2):
        q=qd([a,b])
        for p in places:
            ck(hasse(q,p)==hil(-1,-1,p)*hil(-a,-b,p));ck(hasse(q+q,p)==1)
    for aa in product(range(2,10),repeat=3):
        q=qd(aa);ck(isqrt(prod(q))**2==prod(q))
        for p in places:ck(hasse(q,p)==1)
    for p in places:
        ck(hil(-10,-35,p)==hil(-1,-1,p));ck(hil(-5,-5,p)==hil(-1,-1,p))
    ck(hasse(qd([2,7]),7)==-1)
    return checks
