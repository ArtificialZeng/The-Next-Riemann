from math import comb
from fractions import Fraction

def verify():
    checks = 0
    def ck(condition):
        nonlocal checks
        assert condition
        checks += 1
    def mm(A, B):
        return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))
    def add(A,B):
        return tuple(tuple(A[i][j]+B[i][j] for j in range(4)) for i in range(4))
    def scale(c,A):
        return tuple(tuple(c*x for x in row) for row in A)
    def powers(A,n,I):
        P=[I]
        for _ in range(n): P.append(mm(P[-1],A))
        return P
    I=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    for a in range(1,7):
        for b in range(1,8):
            for u in range(-2,3):
                for v in range(-2,3):
                    A,B=a+u,b+v
                    X=((0,A,0,0),(1,0,0,0),(0,0,0,A),(0,0,1,0))
                    Y=((0,0,B,A),(0,0,1,B),(1,0,0,0),(0,1,0,0))
                    ck(mm(X,Y)==mm(Y,X))
                    ck(mm(X,X)==scale(A,I))
                    ck(mm(Y,Y)==add(scale(B,I),X))
                    XP,YP=powers(X,8,I),powers(Y,8,I)
                    for r in range(9):
                        for s in range(9):
                            M=mm(XP[r],YP[s])
                            t=sum(M[i][i] for i in range(4))
                            expected=(0 if s%2 else sum(
                                comb(s//2,k)*B**(s//2-k)*A**((r+k)//2)
                                for k in range(s//2+1) if (r+k)%2==0))
                            ck(t==4*expected)
    for a in range(-15,31):
        for b in range(-15,31):
            exact=(a>=2 and b>=2 and (b-2)**2>=a+2)
            corners=all(a+u>=0 and b+v>=0 and (b+v)**2>=a+u
                        for u in (-2,2) for v in (-2,2))
            ck(exact==corners)
            onto=(a>=2 and (b>=2 or (2-b)**2<=a-2))
            corners_onto=all(a+u>=0 and (b+v>=0 or (b+v)**2<=a+u)
                             for u in (-2,2) for v in (-2,2))
            ck(onto==corners_onto)
    ck(3>=2 and 5>=2 and (5-2)**2>=3+2)
    ck(3>=2 and (3-2)**2<3+2)
    for i in range(1,200):
        u=Fraction(i,100)
        for j in range(1,50):
            v=-2+Fraction(j,100)
            ck(3+v>0 and (3+v)**2<3+u)
    def arc(i):
        return 0 if i%2 else comb(i,i//2)
    def translate_moment(c,p):
        return sum(comb(p,k)*c**(p-k)*arc(k) for k in range(p+1))
    def moment(a,b,r,s):
        if s%2: return 0
        j=s//2
        return sum(comb(j,k)*translate_moment(b,j-k)*translate_moment(a,(r+k)//2)
                   for k in range(j+1) if (r+k)%2==0)
    for r,s,expected in [(1,0,0),(0,1,0),(2,0,3),(4,0,11),(0,2,5),(0,4,30),(1,2,3)]:
        ck(moment(3,5,r,s)==expected)
    from itertools import product
    for d in range(1,6):
        for m in range(1,9):
            mons=[a for a in product(range(m+1),repeat=d) if sum(a)<=m]
            N=comb(m+d,d)
            ck(len(mons)==N)
            ck(sum(map(sum,mons))==d*comb(m+d,d+1))
            ck((d+1)*sum(map(sum,mons))==d*m*N)
    return checks
if __name__=='__main__':
    print(verify(),'exact JASR critical-pullback supporting checks passed.')
