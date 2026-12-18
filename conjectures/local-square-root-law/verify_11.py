"""Exact checks for the communication bounds. Python 3.10+, standard library.
The CSV records protocols, not just their scores. No random sampling or numerical SVD.
"""
import csv
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from pathlib import Path
from math import prod
OUT=Path(__file__).resolve().parent

def characters(p):
    squares={x*x%p for x in range(1,p)}
    return [1 if x==0 or x in squares else -1 for x in range(p)]

def make(p,A,B):
    h=characters(p)
    return tuple(tuple(h[(x-y)%p] for y in B) for x in A)
def kron(W,V):
    return tuple(tuple(a*b for a in row for b in col) for row in W for col in V)
def transpose(M):return tuple(zip(*M))
def dims(W):return len(W),len(W[0])
def gram(M):
    return [[sum(x*y for x,y in zip(a,b)) for b in M] for a in M]
def pos_def(G,t):
    # tI-G positive definite iff every successive Schur pivot is positive.
    R=[[t*(i==j)-x for j,x in enumerate(row)] for i,row in enumerate(G)]
    while R:
        if R[0][0]<=0:return False
        R=[[x-r[0]*y/R[0][0] for x,y in zip(r[1:],R[0][1:])] for r in R[1:]]
    return True
def norm2(W):
    G=gram(W if len(W)<=len(W[0]) else transpose(W))
    if all(t==G[0][0]*(i==j) for i,r in enumerate(G) for j,t in enumerate(r)):
        return F(G[0][0]),F(G[0][0])
    lo=F(0);hi=F(prod(dims(W))+1)
    for _ in range(42):
        mid=(lo+hi)/2
        if pos_def(G,mid):hi=mid
        else:lo=mid
    assert not pos_def(G,lo) and pos_def(G,hi)
    return lo,hi
def signs(n):
    return ((1,)+t for t in product((-1,1),repeat=n-1))

def leaf(W,I,J):
    # Each leaf may give a different sign to each local input.
    def pair(s):
        z=[sum(t*W[i][j] for t,i in zip(s,I)) for j in J]
        return sum(map(abs,z)),s,tuple(1 if v>=0 else -1 for v in z)
    return max(pair(s) for s in signs(len(I)))

def partitions(I):
    for j in range(len(I)-1):
        for small in combinations(I[1:],j):
            A=I[:1]+small
            yield A,tuple(i for i in I if i not in A)
def tree(W):
    u,v=dims(W)
    @lru_cache(None)
    def solve(I,J,c):
        if c==0:return leaf(W,I,J)[0]
        opt=solve(I,J,c-1)
        if opt==len(I)*len(J):return opt
        for A,B in partitions(I):
            opt=max(opt,solve(A,J,c-1)+solve(B,J,c-1))
        for A,B in partitions(J):
            opt=max(opt,solve(I,A,c-1)+solve(I,B,c-1))
        return opt
    return [F(solve(tuple(range(u)),tuple(range(v)),c),u*v) for c in (0,1,2)]

def bucket(W,L):
    u,v=dims(W);L=min(L,u)
    a=[]; b=[]; score=0
    for l in range(L):
        I=tuple(range(l,u,L))
        z,s,t=leaf(W,I,tuple(range(v)))
        a.append(s);b.append(t);score+=z
        assert z*z*3>=len(I)*v*v  # real Rademacher fourth-moment lower bound
    i1=[a[i%L][i//L] for i in range(u)]
    i2=[b[i%L] for i in range(u)]
    # explicit inner-product factorization of the signed correlation matrix
    U=[tuple(i1[i]*(j==i%L) for j in range(L)) for i in range(u)]
    V=transpose(b)
    C=tuple(tuple(sum(x*y for x,y in zip(s,t)) for t in V) for s in U)
    assert all(C[i][j]==i1[i]*i2[i][j] for i in range(u) for j in range(v))
    assert sum(C[i][j]*W[i][j] for i in range(u) for j in range(v))==score
    assert max(sum(t*t for t in r) for r in U)==1
    assert max(sum(t*t for t in r) for r in V)==L
    return F(score,u*v),L,(tuple(i1),tuple(b))
def witness(mats,c,d):
    A=B=((1,),)
    for W in mats:
        if len(W)<=len(W[0]):A=kron(A,W)
        else:B=kron(B,transpose(W))
    m=len(A)*len(B)
    ca=0
    while ca<c and d**ca<len(A):ca+=1
    sa,la,wa=bucket(A,d**ca)
    sb,lb,wb=bucket(B,d**(c-ca))
    assert la*lb<=d**c
    assert F(la*lb,m)*d>=min(F(d**c,m),F(1))
    assert (sa*sb)**2>=min(F(d**c,m),F(1))/(36*d)
    return sa*sb,la*lb,(wa,wb)
def chsh(p):
    for A in combinations(range(p),2):
        for B in combinations(range(p),2):
            W=make(p,A,B)
            if prod(a for r in W for a in r)==-1:
                assert gram(W)==[[2,0],[0,2]]
                return A,B
def examples(p):
    A,B=chsh(p)
    n=min(p-1,7)
    yield 'single',[(tuple(range(n)),tuple((3*i+1)%p for i in range(n)))]
    yield 'bell',[(A,B)]
    yield 'bell2',[(A,B),(A,B)]
    A3=A+(next(t for t in range(p) if t not in A),)
    B3=B+(next(t for t in range(p) if t not in B),)
    yield 'split',[(A,B3),(A3,B)]
def test(p,tag,lists):
    mats=[make(p,A,B) for A,B in lists]
    W=((1,),);lo=hi=F(1)
    for T in mats:
        W=kron(W,T)
        l,h=norm2(T);lo*=l;hi*=h
    u,v=dims(W);m=prod(min(dims(T)) for T in mats)
    lo/=u*v;hi/=u*v
    assert hi-lo < F(1,10**9)
    opt=tree(W)
    # L^2 of the test itself: its local spectral ratio is <= T_p^{2k}.
    scores=[]
    for c,b in enumerate(opt):
        C,CL,CW=witness(mats,c,2)
        Q,QL,QW=witness(mats,c,4)
        assert C<=b<=1 and Q<=1
        assert b*b<=2**c*lo and Q*Q<=4**c*lo
        assert C*C<=CL*lo and Q*Q<=QL*lo
        scores.append((C,Q))
        yield [p,tag,c,str(lists),u,v,m,str(lo),str(hi),str(b),str(C),CL,str(CW),str(Q),QL,str(QW)]
    if tag.startswith('bell'):
        # X = W/sqrt(m), realized by independent EPR pairs with two orthogonal
        # Alice observables Z,X and Bob observables given by the signed columns.
        # gamma2(X)<=1 from the factorization I, W^T/sqrt(m).
        # Orthogonality yields ||X||_* = m, so gamma2(X)>=1 as well.
        assert u==v==m and gram(W)==[[m*(i==j) for j in range(m)] for i in range(m)]
        assert lo==hi==F(1,m)
        assert scores[1][1]==1
    print(p,tag,'dims',u,v,'m',m,'rho^2',lo,hi,'best',*(str(x) for x in opt),
          'buckets',*(f'({a},{b})' for a,b in scores))
if __name__=='__main__':
    rows=[]
    for p in (5,7,11,13):
        for tag,L in examples(p):
            rows.extend(test(p,tag,L))
    with (OUT/'communication_11.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['p','case','c','lists','u','v','m','rho2_lo','rho2_hi','classical_opt',
                    'classical_bucket','classical_gamma2_sq_cap','classical_signs',
                    'dense_bucket','dense_gamma2_sq_cap','dense_signs'])
        w.writerows(rows)
    print(len(rows),'exact protocol records. Bell witnesses: gamma2=1, bias^2=1/m.')
