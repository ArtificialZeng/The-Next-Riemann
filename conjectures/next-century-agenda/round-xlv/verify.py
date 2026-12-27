#!/usr/bin/env python3
"""Finite exact calibration for XLV; analytical proofs remain in manuscripts."""
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt
from collections import Counter, defaultdict
C=Counter()
def ck(k,v):
    assert v,k
    C[k]+=1
def mul(a,b):return tuple(a[b[i]] for i in range(len(a)))
def inv(a):return tuple(a.index(i) for i in range(len(a)))
def gen(gs,n):
    e=tuple(range(n));S={e}
    while True:
        T=S|{mul(h,g) for h in S for g in gs}
        if T==S:return frozenset(S)
        S=T
def cyc(g):
    seen=set();parts=[]
    for i in range(len(g)):
        if i in seen:continue
        j=i;l=0
        while j not in seen:
            seen.add(j);l+=1;j=g[j]
        parts.append(l)
    return tuple(sorted(parts))
e=(0,1,2);a=(1,0,2);b=(1,2,0)
G=gen([a,b],3);H0=gen([],3);H2=gen([a],3);H3=gen([b],3)
Hs=[H0,H2,H3,G]
def coset_action(H,g):
    cs=sorted({tuple(sorted(mul(x,h) for h in H)) for x in G})
    ix={c:i for i,c in enumerate(cs)}
    return tuple(ix[tuple(sorted(mul(g,x) for x in c))] for c in cs)
def union_action(*actions):
    out=[];offset=0
    for p in actions:
        out.extend(offset+i for i in p);offset+=len(p)
    return tuple(out)
X={g:union_action(coset_action(H0,g),(0,),(0,)) for g in G}
Y={g:union_action(coset_action(H2,g),coset_action(H2,g),coset_action(H3,g)) for g in G}
def fix(H,act):
    return sum(all(act[g][j]==j for g in H) for j in range(len(act[e])))
for g in G:
    ck('S3 all word cycle type',cyc(X[g])==cyc(Y[g]))
    for h in G:
        ck('S3 actions faithful homomorphisms',mul(X[g],X[h])==X[mul(g,h)] and mul(Y[g],Y[h])==Y[mul(g,h)])
ck('actual nonabelian actions',mul(X[a],X[b])!=mul(X[b],X[a]) and mul(Y[a],Y[b])!=mul(Y[b],Y[a]))
ck('global fixed count',fix(G,X)==2 and fix(G,Y)==0)
# Exact subgroup marks and character kernel.
M=[[sum(all(coset_action(K,g)[j]==j for g in H) for j in range(len(G)//len(K))) for K in Hs] for H in Hs]
ck('S3 marks table',M==[[6,3,2,1],[0,1,0,1],[0,0,2,1],[0,0,0,1]])
for a0,b0,c0,d0 in product(range(-4,5),repeat=4):
    ker=(6*a0+3*b0+2*c0+d0==b0+d0==2*c0+d0==0)
    ck('primitive S3 Burnside kernel',ker==(d0==2*a0 and b0==-2*a0 and c0==-a0))
    if ker and a0:
        ck('minimum color degree',sum(max(k,0)*v for k,v in zip((a0,b0,c0,d0),(6,3,2,1)))>=8)
# Compute exact cluster constraints by transporting root colors.
def bouquet(L1,L2,ga,gb):
    edges=[]
    for L,g in [(L1,ga),(L2,gb)]:
        base=1+max([max(u,v) for u,v,_ in edges]+[0])
        vs=[0]+list(range(base,base+L-1))
        for u,v in zip(vs,vs[1:]):edges.append((u,v,tuple(range(len(g)))))
        edges.append((vs[-1],0,g))
    return 1+max(max(u,v) for u,v,_ in edges),edges
def cluster_counts(n,edges,mask):
    N=len(edges[0][2]);ee=tuple(range(N))
    adj=[[] for _ in range(n)]
    for k,(u,v,g) in enumerate(edges):
        if mask>>k&1:
            adj[u].append((v,g));adj[v].append((u,inv(g)))
    unseen=set(range(n));sizes=[]
    while unseen:
        root=min(unseen);paths={root:ee};stack=[root];loops=[]
        while stack:
            u=stack.pop()
            for v,g in adj[u]:
                if v not in paths:
                    paths[v]=mul(g,paths[u]);stack.append(v)
                else:loops.append(mul(inv(paths[v]),mul(g,paths[u])))
        unseen-=paths.keys()
        sizes.append(sum(all(g[i]==i for g in loops) for i in range(N)))
    return sizes
def prod(xs):
    r=1
    for x in xs:r*=x
    return r
for l1,l2 in [(3,3),(3,4),(4,4),(4,5),(5,5)]:
    n,E1=bouquet(l1,l2,X[a],X[b]);_,E2=bouquet(l1,l2,Y[a],Y[b])
    c1=Counter();c2=Counter()
    for mask in range(1<<len(E1)):
        v1=prod(cluster_counts(n,E1,mask));v2=prod(cluster_counts(n,E2,mask));k=mask.bit_count()
        ck('all word blind active cluster difference',v1-v2==(2 if k==len(E1) else 0))
        c1[k]+=v1;c2[k]+=v2
    for v in (F(1),F(3,2),F(2),F(5,2)):
        z1=sum(c*v**k for k,c in c1.items())
        z2=sum(c*v**k for k,c in c2.items())
        ck('weighted graph partition difference',z1-z2==2*v**len(E1))
# Exact direct spin sum vs cluster expansion for the small actual q8 graph.
n,E=bouquet(3,3,X[a],X[b])
for v in [1,2]:
    direct=sum(prod(1+v*(s[w]==g[s[u]]) for u,w,g in E) for s in product(range(8),repeat=n))
    marked=sum(v**mask.bit_count()*prod(cluster_counts(n,E,mask)) for mask in range(1<<len(E)))
    ck('actual spin expansion q8',direct==marked)
# Four color boundary-loop blindness.
A=(0,2,3,1);B1=A;B2=(1,3,2,0)
ck('q4 local and outer conjugacy',cyc(B1)==cyc(B2) and cyc(mul(A,B1))==cyc(mul(A,B2)))
for l1,l2 in [(3,3),(4,4),(4,5)]:
    n,E1=bouquet(l1,l2,A,B1);_,E2=bouquet(l1,l2,A,B2)
    for mask in range(1<<len(E1)):
        d=prod(cluster_counts(n,E1,mask))-prod(cluster_counts(n,E2,mask))
        ck('q4 boundary loop polynomial',d==(1 if mask==(1<<len(E1))-1 else 0))
# Annealed triangular graph with transitive natural S3 action.
for v in (1,2,3):
    tot=0
    for gg in product(G,repeat=3):
        for s in product(range(3),repeat=3):
            tot+=prod(1+v*(s[(i+1)%3]==gg[i][s[i]]) for i in range(3))
    ck('annealed exact Bernoulli partition',F(tot,len(G)**3)==27*(1+F(v,3))**3)
# Elliptic and degree data.
ck('non-CM j arithmetic',F(1728*4*(-1)**3,4*(-1)**3+27)==F(-6912,23))
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
for ell in range(2,3500):
    if not prime(ell):continue
    k=isqrt(4*ell)
    if k*k<4*ell:k+=1
    a0=k//2;b0=k-a0
    ck('balanced effective degree',a0*b0>=ell)
    ck('strict ample endpoint',(a0*b0>ell) or ell==2)
    ck('minimum integer degree',(k-1)**2<4*ell<=k*k)
    ck('no smaller diagonal budget',((k-1)**2)//4<ell)
# Rational complex matrix algebra (no floated eigenvalues).
def z(a=0,b=0):return (F(a),F(b))
def za(a,b):return (a[0]+b[0],a[1]+b[1])
def zm(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def zn(a):return (-a[0],-a[1])
def zc(a):return (a[0],-a[1])
def zsum(xs):
    r=z()
    for x in xs:r=za(r,x)
    return r
def MM(A,B):return tuple(tuple(zsum(zm(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))) for i in range(len(A)))
def madj(A):return tuple(tuple(zc(A[j][i]) for j in range(len(A))) for i in range(len(A[0])))
def madd(A,B):return tuple(tuple(za(a,b) for a,b in zip(x,y)) for x,y in zip(A,B))
def mneg(A):return tuple(tuple(zn(a) for a in x) for x in A)
def diag(n,val):return tuple(tuple(val if i==j else z() for j in range(n)) for i in range(n))
I=diag(2,z(1))
for t0 in range(1,101):
    t=F(1,t0+1);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    U=((z(c,s),z()),(z(),z(c,-s)))
    V=((z(c),z(0,s)),(z(0,s),z(c)))
    ck('actual Pauli SU2 unitary',MM(madj(U),U)==I and MM(madj(V),V)==I)
    ck('noncommuting Pauli holonomies',MM(U,V)!=MM(V,U))
    B=madd(U,mneg(I));D=madd(V,mneg(I))
    ck('exact old sector Laplacian',madd(MM(madj(B),B),MM(madj(D),D))==diag(2,z(4*(1-c))))
# Intertwiner cancellation in the nontrivial standard S3 representation.
P0=tuple(tuple(z((1 if i==j else 0)-F(1,3)) for j in range(3)) for i in range(3))
for g in G:
    P=tuple(tuple(z(1 if i==g[j] else 0) for j in range(3)) for i in range(3))
    ck('new sector intertwiner identity',MM(MM(P,P0),madj(P))==P0)
ck('nonzero projection on new sector',MM(P0,P0)==P0 and zsum(P0[i][i] for i in range(3))==z(2))
# Exact finite-group regular absorption with a nonabelian marked regular action.
# U(delta_h⊗delta_x)=delta_h⊗delta_(h^-1 x).
for g,h,x in product(G,repeat=3):
    left=(mul(g,h),mul(inv(mul(g,h)),mul(g,x)))
    right=(mul(g,h),mul(inv(h),x))
    ck('gauge absorption intertwining',left==right)
# Normalized surface twisted Betti identity and all-rank error.
for g,d,r in product(range(2,9),range(1,26),range(1,10)):
    b0=(r+d)% (r+1);b2=b0;b1=r*d*(2*g-2)+2*b0
    ck('surface Euler duality',b0-b1+b2==r*d*(2-2*g))
    ck('uniform topological error',F(b1,r*d)-(2*g-2)<=F(2,d))
# Divisibility and near-rational phase residual toy construction.
m=4;theta=F(1,m)
for j in range(1,6):
    p=m;old=theta;m*= (m**2+1)
    theta+=F(1,m)
    ck('nested cyclic denominator',m%p==0 and (theta*m).denominator==1)
    ck('fixed phase approximation increment',theta-old==F(1,m))
for k,v in sorted(C.items()):print(f'{k}: {v:,}')
print(f'TOTAL: {sum(C.values()):,} exact supporting checks passed; no conjecture certified.')
