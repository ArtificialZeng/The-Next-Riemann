from fractions import Fraction as F
from itertools import product,combinations
from gluing_verify import det,mm,tr
def eye(n):return [[int(i==j)for j in range(n)]for i in range(n)]
def scale(c,A):return [[c*x for x in row]for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def kron(A,B):return [[A[i][j]*B[k][l] for j in range(len(A[0]))for l in range(len(B[0]))]for i in range(len(A))for k in range(len(B))]
def verify():
    nchecks=0
    def ck(x):
        nonlocal nchecks
        assert x
        nchecks+=1
    def folded(p):
        h=(p-1)//2;T=[[0]*h for _ in range(h)];T[-1][-1]=-1
        for i in range(h-1):T[i][i+1]=T[i+1][i]=1
        return T
    def krylov(T):
        h=len(T);v=[[int(i==0)]for i in range(h)];cols=[]
        for _ in range(h):cols.append([x[0]for x in v]);v=mm(T,v)
        return tr(cols)
    for p in (3,5,7,11,13,17,19,23,29,31):
        T=folded(p);h=len(T);K=krylov(T)
        ck(T==tr(T));ck(det(K)==1);ck(det(mm(tr(K),K))==1)
        pw=[eye(h)]
        for _ in range(2*h-2):pw.append(mm(pw[-1],T))
        H=[[sum(pw[i+j][k][k] for k in range(h))for j in range(h)]for i in range(h)]
        ck(det(H)==p**(h-1))
        ck(sum(T[i][i]+2 for i in range(h))==2*h-1)
    for p,q in combinations((3,5,7,11),2):
        T,U=folded(p),folded(q);m=len(T)*len(U)
        A=kron(T,eye(len(U)));C=kron(eye(len(T)),U)
        ck(mm(A,C)==mm(C,A));ck(det(kron(krylov(T),krylov(U)))==1)
        for a in range(1,6):
            I=eye(m);B=scale(a,I)+I
            ck(mm(tr(B),B)==scale(a*a+1,I))
            for M in (A,C):
                D=[r+[0]*m for r in M]+[[0]*m+r for r in M]
                ck(mm(D,B)==mm(B,M))
    for a,b in product(range(-3,4),repeat=2):
        A=[[0,0,0],[0,1,0],[0,0,0]];C=[[0,0,0],[0,0,0],[0,0,1]]
        z=[1,2,3];P=[[i*j for j in z]for i in z]
        R=add(A,scale(-a,P));S=add(C,scale(-b,P));U=add(scale(a,C),scale(-b,A))
        ck(add(mm(R,S),scale(-1,mm(S,R)))==add(mm(U,P),scale(-1,mm(P,U))))
        ck((mm(R,S)==mm(S,R))==(a==b==0))
    # Exact rational Serre-Smith witness.
    a,b,c=F(9,100),F(441,100),F(1,5);A,B=F(36,25),F(27,25)
    ck(F(63,100)**2==a*b);ck(A<B**5);ck(A**3*a*b>1);ck(c*F(63,100)+(1-c)*(a+b)/2==F(963,500))
    for h in range(1,60):
        for r in range(1,20):
            delta=2-F(1,h)-F(963,500)
            if delta>0:
                alpha=delta/(r+delta);ck(r*alpha==delta*(1-alpha));ck(0<alpha<1)
    # PSD trace calibration via integer lower triangular path basis.
    for n in range(1,30):
        B=eye(n)
        for i in range(1,n):B[i][i-1]=1
        C=mm(B,tr(B));ck(sum(C[i][i]for i in range(n))==2*n-1);ck(det(C)==1)
    return nchecks
