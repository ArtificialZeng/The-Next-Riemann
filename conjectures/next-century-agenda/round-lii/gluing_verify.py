from fractions import Fraction as F
from itertools import product
from math import gcd

def det(A):
    A=[list(map(F,row)) for row in A];n=len(A);z=F(1)
    for k in range(n):
        i=next((i for i in range(k,n) if A[i][k]),None)
        if i is None:return F(0)
        if i!=k:A[k],A[i]=A[i],A[k];z=-z
        v=A[k][k];z*=v
        for j in range(k+1,n):
            c=A[j][k]/v
            for l in range(k+1,n):A[j][l]-=c*A[k][l]
            A[j][k]=0
    return z

def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return list(map(list,zip(*A)))

def verify():
    nchecks=0
    def ck(x):
        nonlocal nchecks
        assert x
        nchecks+=1
    for tail in product(range(-3,4),repeat=4):
        v=[1]+list(tail);h=sum(x*x for x in v)
        W=[[-x for x in tail]]+[[int(i==j) for j in range(4)] for i in range(4)]
        B=[[a]+w for a,w in zip(v,W)]
        ck(abs(det(B))==h)
        ck(det(mm(tr(W),W))==h)
        ck(mm([v],W)==[[0,0,0,0]])
        P=[[F(a*b,h) for b in v] for a in v]
        ck(mm(P,P)==P)
        ck(sum(P[i][i] for i in range(5))==1)
        ck(det(mm(tr(B),B))==h*h)
        ck(all((h*x).denominator==1 for row in P for x in row))
        # Actual simultaneous symmetric matrices with primitive difference vector.
        xs=[[[3*int(i==j)+c*v[i]*v[j] for j in range(5)]for i in range(5)] for c in (1,2,-3)]
        ck(all(mm(X,Y)==mm(Y,X) for X in xs for Y in xs))
        ck([sum(xs[0][i][j]*v[j] for j in range(5)) for i in range(5)]==[(3+h)*x for x in v])
    # Same ordinary Gram spectra, different lattice shortest value.
    A=[[1,0],[0,26]];B=[[17,12],[12,10]]
    U=[[F(3,5),F(-4,5)],[F(4,5),F(3,5)]]
    ck(mm(mm(tr(U),A),U)==B)
    ck(det(A)==det(B)==26)
    ck(A[0][0]+A[1][1]==B[0][0]+B[1][1]==27)
    for x,y in product(range(-8,9),repeat=2):
        ck(17*x*x+24*x*y+10*y*y>=x*x+y*y)
        if x or y:ck(17*x*x+24*x*y+10*y*y>=3)
    ck(17-24+10==3)
    # Joint gcd formula on several rational sites and selected orthogonal projections.
    H=[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]
    P=[[[F(H[i][k]*H[j][k],4)for j in range(4)]for i in range(4)]for k in range(4)]
    for sites in [((0,0),(4,0),(0,4),(4,4)),((1,5),(5,9),(13,1),(9,17))]:
        M=[[[sum(s[z]*p[i][j] for s,p in zip(sites,P))for j in range(4)]for i in range(4)]for z in range(2)]
        ck(all(x.denominator==1 for A in M for row in A for x in row))
        ck(mm(M[0],M[1])==mm(M[1],M[0]))
        for k,s in enumerate(sites):
            h=1
            for j,t in enumerate(sites):
                if j!=k:h*=gcd(abs(s[0]-t[0]),abs(s[1]-t[1]))
            ck(all((h*x).denominator==1 for row in P[k] for x in row))
    return nchecks
