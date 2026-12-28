from itertools import product
from fractions import Fraction

def bareiss(M):
    A=[list(row) for row in M]; n=len(A); den=1; sign=1
    for k in range(n-1):
        if A[k][k]==0:
            u=next((i for i in range(k+1,n) if A[i][k]),None)
            if u is None: return 0
            A[k],A[u]=A[u],A[k]; sign=-sign
        piv=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=A[i][j]*piv-A[i][k]*A[k][j]
                q,rem=divmod(x,den); assert not rem
                A[i][j]=q
            A[i][k]=0
        den=piv
    return sign*A[-1][-1]

def verify():
    checks=0
    def ck(x):
        nonlocal checks
        assert x
        checks+=1
    for n in range(2,9):
        for c,a,g,b,d in product((-1,0,2),repeat=5):
            M=[[0]*(2*n) for _ in range(2*n)]
            for u,t,coef in ((0,0,c),(1,0,a),(-1,0,g),(0,1,b),(1,1,d)):
                for i,s in product(range(n),range(2)):
                    j=(u+(-1)**t*i)%n; h=(t+s)%2
                    M[2*j+h][2*i+s]+=coef
            D0=c*c+a*a+g*g-b*b-d*d; D1=c*(a+g)-b*d; D2=a*g
            C=[[0]*n for _ in range(n)]
            for i in range(n):
                for u,coef in ((0,D0),(1,D1),(-1,D1),(2,D2),(-2,D2)):
                    C[(i+u)%n][i]+=coef
            ck(bareiss(M)==bareiss(C))
        C=[[0]*n for _ in range(n)]
        for i in range(n):
            for u,coef in ((0,2),(1,-1),(-1,-1)): C[(i+u)%n][i]+=coef
        ck(bareiss(C)==0)
    for D in range(1,15):
        for t in [Fraction(i,7) for i in range(-10,11)]:
            v=[(-t)**j for j in range(D)]
            w=[t*v[j]+(v[j+1] if j<D-1 else 0) for j in range(D)]
            ck(w == [0]*(D-1)+[t*(-t)**(D-1)])
    return checks
if __name__=='__main__':
    print(verify(),'CSSC exact supporting checks passed.')
