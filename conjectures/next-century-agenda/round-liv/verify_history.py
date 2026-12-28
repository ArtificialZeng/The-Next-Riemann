from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
from math import comb,prod

def run():
    checks=0
    def ck(ok):
        nonlocal checks
        assert ok
        checks+=1
    def matches(V):
        if not V:yield ();return
        i=V[0]
        for j in V[1:]:
            for M in matches(tuple(x for x in V if x not in (i,j))):
                yield ((i,j),)+M
    def swap(v,i,j):
        a=list(v);a[i],a[j]=a[j],a[i];return tuple(a)
    def mm(A,B):
        return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
    def row_times(a,Q):
        return [sum(a[i]*Q[i][j] for i in range(len(a))) for j in range(len(a))]
    for N in (2,4,6,8,10):
        V=tuple(range(N));M=list(matches(V));edges=list(combinations(V,2))
        c=Counter(e for m in M for e in m)
        ck(len(c)==len(edges))
        for e in edges:ck(c[e]*(N-1)==len(M))
        for m in M:
            ck(sorted(i for e in m for i in e)==list(V))
        if N<=8:
            states=list(product((-1,1),repeat=N))
            for i,j in edges:
                ck(sum(v[i]!=v[j] for v in states)==len(states)//2)
                for v in states:
                    w=swap(v,i,j)
                    ck(sum(v)==sum(w) and sum(x*x for x in v)==sum(x*x for x in w))
        K=N-1
        if N<=8:
            for m in range(1,6):
                total,distinct,repeat,pairs=0,0,0,0
                for h in product(range(K),repeat=m):
                    total+=1
                    distinct+=len(set(h))
                    repeat+=len(set(h))<m
                    pairs+=sum(h[i]==h[j] for i,j in combinations(range(m),2))
                ck(total==K**m)
                ck(distinct==K*(K**m-(K-1)**m))
                fall=prod(range(K-m+1,K+1)) if m<=K else 0
                ck(repeat==K**m-fall)
                ck(pairs*K==comb(m,2)*total)
    for N in (2,3,4):
        for L in (2,3):
            xstates=list(product(range(L),repeat=N));vstates=list(product((-1,1),repeat=N))
            for v in vstates:
                for i in range(N):
                    images={tuple((x[j]+v[j])%L if j==i else x[j] for j in range(N)) for x in xstates}
                    ck(len(images)==len(xstates))
    for N in range(2,21):
        a=F(N,N-1)
        Q=[[F(1,N-1) if i!=j else F(-1) for j in range(N)] for i in range(N)]
        Q2=mm(Q,Q)
        for i,j in product(range(N),repeat=2):ck(Q2[i][j]==-a*Q[i][j])
        ck(sum(Q[0])==0)
    for N in range(2,13):
        V=set(range(N));E=list(combinations(range(N),2))
        for k in range(1,min(N//2,4)+1):
            A=set(range(k));Q=[[F(0) for _ in range(k+1)] for _ in range(k+1)]
            for r in range(k+1):
                if r:Q[r][r-1]=F(r*(N-2*k+r),N-1)
                if r<k:Q[r][r+1]=F((k-r)**2,N-1)
                Q[r][r]=-sum(Q[r]);ck(sum(Q[r])==0)
            for B0 in combinations(range(N),k):
                B=set(B0);r=len(B&A);ct=Counter()
                for i,j in E:
                    if (i in B)!=(j in B):
                        C=B^{i,j};ct[len(C&A)]+=1
                if r:ck(ct[r-1]==r*(N-2*k+r))
                if r<k:ck(ct[r+1]==(k-r)**2)
                ck(sum(ct.values())==k*(N-k))
            pi=[comb(k,r)*comb(N-k,k-r) for r in range(k+1)]
            ck(sum(pi)==comb(N,k))
            for r in range(k):ck(pi[r]*Q[r][r+1]==pi[r+1]*Q[r+1][r])
            if k==2:
                x=[F(0),F(0),F(1)]
                c0=F(2,N*(N-1));c1=F(2,N);c2=F(N-3,N-1);ck(c0+c1+c2==1)
                for m in range(1,13):
                    x=row_times(x,Q)
                    ck(x[2]==c1*(-F(N,N-1))**m+c2*(-2)**m)
    for k in range(1,13):
        Q=[[F(0)]*(k+1) for _ in range(k+1)]
        for r in range(1,k+1):
            Q[r][r]=-r;Q[r][r-1]=r
        x=[F(0)]*k+[F(1)]
        for m in range(16):
            ck(x[0]==sum((-1)**j*comb(k,j)*(-j)**m for j in range(k+1)))
            x=row_times(x,Q)
    for N in (4,6):
        W=[(s,-s)+v for s in (-1,1) for v in product((-1,1),repeat=N-2)]
        A={0,1}
        for perm in permutations(range(N)):
            B={perm[0],perm[1]};c=sum(w[perm[0]]!=w[perm[1]] for w in W)
            ck(2*c==len(W)*(1+(B==A)))
        V=list(product((-1,1),repeat=N))
        for k in range(1,N//2+1):
            A=set(range(k))
            for B0 in combinations(range(N),k):
                B=set(B0);q=sum(prod(v[i] for i in A)*prod(v[i] for i in B) for v in V)
                ck(q==len(V)*(A==B))
    return checks
if __name__=='__main__':print(run())
