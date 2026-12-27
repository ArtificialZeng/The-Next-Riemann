#!/usr/bin/env python3
"""Exact finite support for ORSA Phase 1. Not a proof of the open law."""
from collections import Counter
from itertools import product, combinations
import random
import math
import numpy as np

checks = Counter()
def ck(v, label):
    assert bool(v), label
    checks[label] += 1

def rank(a, p):
    A = np.array(a, dtype=np.int64, copy=True) % p
    if A.ndim != 2:
        raise ValueError(A.shape)
    m,n=A.shape
    r=0
    for j in range(n):
        nz=np.flatnonzero(A[r:,j])
        if not len(nz):
            continue
        i=r+int(nz[0])
        if i != r:
            A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        rows=np.flatnonzero(A[r+1:,j])+r+1
        if len(rows):
            A[rows,j:]=(A[rows,j:]-A[rows,j,None]*A[r,None,j:])%p
        r+=1
        if r==m: break
    return r

def mul(x,y,n=None):
    a,b,c=x; d,e,f=y
    out=(a+d,b+e,c+f+a*e)
    return tuple(v%n for v in out) if n else out

def inv(x,n=None):
    a,b,c=x
    out=(-a,-b,-c+a*b)
    return tuple(v%n for v in out) if n else out

def perm_mat(perm):
    n=len(perm)
    P=np.zeros((n,n),dtype=np.int64)
    P[perm,np.arange(n)]=1
    return P

def heis(N):
    G=list(product(range(N),repeat=3))
    pos={x:i for i,x in enumerate(G)}
    def reg(g):
        return perm_mat(np.array([pos[mul(g,h,N)] for h in G]))
    return G,reg

rng=random.Random(3272026)

# Leading term in the infinite Heisenberg group: bi-order, unique top product,
# nonzero coefficient over prime fields. The proof covers all finite supports.
gbox=list(product(range(-2,3),repeat=3))
for _ in range(600):
    a,b,c=rng.sample(gbox,3)
    if a>b: a,b=b,a
    ck(mul(c,a)<mul(c,b), "heisenberg left order")
    ck(mul(a,c)<mul(b,c), "heisenberg right order")
    A=rng.sample(gbox,rng.randint(1,8))
    B=rng.sample(gbox,rng.randint(1,8))
    prod=[mul(x,y) for x in A for y in B]
    ck(max(prod)==mul(max(A),max(B)), "leading product")
    ck(prod.count(max(prod))==1, "unique leading product")
    p=rng.choice([2,3,5,7,11])
    ca={a:rng.randrange(1,p) for a in A}
    cb={b:rng.randrange(1,p) for b in B}
    C=Counter()
    for a,b in product(A,B): C[mul(a,b)]+=ca[a]*cb[b]
    ck(C[max(prod)]%p!=0,"all-characteristic finite products")

# Actual group actions; rank all scalar Schur complements for both pencils,
# direct block-matrix ranks at representative specializations.
for N in range(2,7):
    G,reg=heis(N)
    q=len(G)
    a=reg((1,0,0)); b=reg((0,1,0)); c=reg((0,0,1))
    I=np.eye(q,dtype=np.int64); O=np.zeros((q,q),dtype=np.int64)
    ab=a@b; ba=b@a
    ck(np.array_equal(ab,c@ba),"actual nonabelian group law")
    ck(np.array_equal(np.linalg.matrix_power(c,N),I),"central order")
    ck(not np.array_equal(ab,ba),"noncommuting regular permutations")
    for p in (2,3,5,7):
        for s,t in product(range(p),repeat=2):
            want=0 if s==1 and t==0 else q
            if t:
                z=(1-s)*pow(t,-1,p)%p
                if pow(z,N,p)==1: want=q-N*N
            C=(s-1)*I+t*c
            ck(rank(C,p)==want,"Heisenberg all-parameter scalar Schur")
            if N<=3 or (s,t) in {(0,0),(1,0),(0,1),(1,1),(2%p,1)}:
                A=np.block([[I,a],[b,s*ba+t*ab]])
                ck(rank(A,p)==q+want,"Heisenberg actual block rank")
            # Abelian family over Z/N × Z/N, arbitrary characteristic.
            if N<=4:
                dim=N*N
                X=np.eye(dim,dtype=np.int64)
                pa=np.array([((i+1)%N)*N+j for i in range(N) for j in range(N)])
                pb=np.array([i*N+(j+1)%N for i in range(N) for j in range(N)])
                u,v=perm_mat(pa),perm_mat(pb)
                C0=np.block([[X,u],[v,(s+t)*(v@u)]])
                ck(rank(C0,p)==dim*(1 if (s+t-1)%p==0 else 2),
                   "abelian rank strata point versus line")
        for z in range(p):
            want=q-N*N if pow((z+1)%p,N,p)==1 else q
            ck(rank((z+1)*I-c,p)==want,"Heisenberg commutator Schur")
            if N<=3 or z in (0,1,p-1):
                M=np.block([[I,O,b],[O,I,a],[a,-b,z*ba]])
                ck(rank(M,p)==2*q+want,"Heisenberg actual commutator block rank")

# Concrete (uniform across models) finite-window Shearer test on perturbed Z
# permutation observations. Good windows are not assumed independent.
for N in (19,31,53):
    for L in (3,5,7):
        W=list(range(-L,L+1)); F=list(range(-2,3))
        J=[w for w in W if all(w-g in W for g in F)]
        for trial in range(20):
            words=set(W)|set(F)|{w-g for w in J for g in F}
            sig={g:(np.arange(N)+g)%N for g in words}
            if trial:
                for _ in range(trial%4+1):
                    g=rng.choice(sorted(words-{0}))
                    x,y=rng.sample(range(N),2)
                    sig[g][x],sig[g][y]=sig[g][y],sig[g][x]
            good=[]
            for x in range(N):
                if len({int(sig[w][x]) for w in W})<len(W): continue
                if all(sig[g][sig[w-g][x]]==sig[w][x] for w in J for g in F):
                    good.append(x)
            covers=np.zeros(N,dtype=np.int64)
            for x in good:
                covers[[sig[w][x] for w in W]]+=1
            ck(np.all(covers<=len(W)),"Shearer cover multiplicity")
            ck(int(sum(len(W)-covers))==(N-len(good))*len(W),"Shearer exact missing singleton count")
            for p in (2,3,5):
                coeff=[rng.randrange(p) for _ in F]
                if not any(coeff): coeff[0]=1
                A=sum(v*perm_mat(sig[g]) for v,g in zip(coeff,F))
                null=N-rank(A,p)
                # Cross-multiply to avoid floats.
                ck(null*len(W)<=len(good)*(len(W)-len(J))+(N-len(good))*len(W),
                   "window uniform scalar nullity bound")
                # Verify every actual local restriction and its independent rows.
                if good:
                    x=good[0]; ix=[int(sig[w][x]) for w in W]
                    rows=[int(sig[w][x]) for w in J]
                    ck(rank(A[np.ix_(rows,ix)],p)==len(J),"local independent equations")
                    ck(np.count_nonzero(A[rows,:])==np.count_nonzero(A[np.ix_(rows,ix)]),
                       "local restriction contains all terms")

# Clock-shift model arithmetic: exact relation over F_p with primitive
# Nth root, mirroring the complex model's full-rank Schur complement.
# The convergence in complex operator norm is established symbolically in text.
for p in (3,5,7,11,13,17,19,23,29,31):
    for N in range(2,p):
        if (p-1)%N:continue
        w=next(z for z in range(1,p) if pow(z,N,p)==1 and
               all(pow(z,d,p)!=1 for d in range(1,N)))
        I=np.eye(N,dtype=np.int64); O=np.zeros((N,N),dtype=np.int64)
        U=np.diag([pow(w,j,p) for j in range(N)])
        V=perm_mat((np.arange(N)+1)%N)
        ck(np.array_equal(U@V%p,w*(V@U)%p),"clock shift exact commutator")
        ck(rank(V@U-U@V,p)==N,"clock shift full rank error")
        ck(rank(np.block([[I,O,V],[O,I,U],[U,-V,O]]),p)==3*N,
           "clock shift three-block obstruction")
        for i,j in product(range(N),repeat=2):
            if (i,j)==(0,0):continue
            R=np.linalg.matrix_power(U.astype(object),i)@np.linalg.matrix_power(V.astype(object),j)
            ck(int(np.trace(R))%p==0,"clock shift fixed-word trace")

# Tensor twist conjugation, actual finite representation of H_2 over F_2.
p=2
G,reg=heis(2)
def R(g):
    i,j,k=g
    return np.array([[1,i,k],[0,1,j],[0,0,1]],dtype=np.int64)
for g,h in product(G,repeat=2):
    ck(np.array_equal(R(g)@R(h)%2,R(mul(g,h,2))),"finite nonabelian representation")
    ck(np.array_equal(R(inv(mul(g,h,2),2))@R(g)@R(h)%2,np.eye(3,dtype=np.int64)),
       "tensor twist block conjugation")
# A finite exact rank comparison on the expanded product Ω×H (size 64).
pos={g:i for i,g in enumerate(G)}
for trial in range(8):
    ss=rng.sample(G,4)
    coeff=[rng.randrange(2) for _ in ss]
    A=np.zeros((64,64),dtype=np.int64)
    B=np.zeros((192,192),dtype=np.int64)
    for f,g in zip(coeff,ss):
        if not f:continue
        perm=np.array([pos[mul(g,x,2)]*8+pos[mul(g,h,2)] for x,h in product(G,repeat=2)])
        P=perm_mat(perm)
        A+=P; B+=np.kron(P,R(g))
    ck(rank(B,2)==3*rank(A,2),"finite twist exact rank multiplication")

# Arithmetic strata and exact no-go models.
for p in (2,3,5,7,11,13,17):
    for ell in (2,3,5,7,11,13,17):
        C=np.array([[1,1],[1,1+ell]],dtype=np.int64)
        ck(rank(C,p)== (1 if ell==p else 2),"genuine prime rank wall")
    ck(rank([[1,-1],[-1,1]],p)==1,"finite torsion half-rank boundary")
    for j in range(2,20):
        ck((math.factorial(j)%p==0)==(j>=p),"factorial table positive characteristic")
# degree of two-band sphere maps from the north pole local orientation signs
preimages=[(1,1),(-1,1),(1,-1)]
ck(sum(x*y for x,y in preimages)==-1,"Chern local degree sum")
ck(sum(-x*y for x,y in preimages)==1,"opposite Chern degree")
# Følner box size/interior for the chosen Heisenberg generators
for L in range(2,17):
    W=set(product(range(-L,L+1),range(-L,L+1),range(-L*L,L*L+1)))
    ck(len(W)==(2*L+1)**2*(2*L*L+1),"Heisenberg Følner size")
    for g in ((1,0,0),(0,1,0),(0,0,1),(-1,2,1)):
        left=sum(mul(g,w) not in W for w in W)
        right=sum(mul(w,g) not in W for w in W)
        # Loose deterministic O(1/L) estimate for this fixed set.
        ck(left*L<=4*len(W) and right*L<=4*len(W),"Heisenberg Følner boundary")

for k,v in sorted(checks.items()):
    print(f"{k}: {v} exact assertions")
print(f"PASS: {sum(checks.values())} exact supporting assertions. ORSA remains open.")
