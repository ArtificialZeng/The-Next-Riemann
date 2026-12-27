#!/usr/bin/env python3
"""Exact finite-field rank stress tests; deliberately not asymptotic evidence."""
import itertools
import random
from collections import Counter
import numpy as np

checks=Counter()
def ck(cond,tag):
    assert bool(cond),tag
    checks[tag]+=1

def rank(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    m,n=A.shape; r=0
    for j in range(n):
        nz=np.flatnonzero(A[r:,j])
        if not len(nz): continue
        i=r+int(nz[0])
        if i!=r: A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        ix=np.flatnonzero(A[r+1:,j])+r+1
        if len(ix): A[ix,j:]=(A[ix,j:]-A[ix,j,None]*A[r,None,j:])%p
        r+=1
        if r==m:break
    return r

def matperm(a):
    n=len(a); A=np.zeros((n,n),dtype=np.int64)
    A[a,np.arange(n)]=1
    return A

def mm(x,y,q):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)

def group(q,step,projective=False):
    def canonical(x):
        return min(x,tuple(-v%q for v in x)) if projective else x
    def mul(x,y):return canonical(mm(x,y,q))
    a=canonical((1,step,0,1)); b=canonical((1,0,step,1))
    I=canonical((1,0,0,1)); G=[I]; pos={I:0}
    for x in G:
        for g in (a,b):
            y=mul(g,x)
            if y not in pos:pos[y]=len(G); G.append(y)
    return [np.array([pos[mul(g,x)] for x in G]) for g in (a,b)]

def inverse(a):return np.argsort(a)
def words(k,R):
    out=[()]
    frontier=[()]
    for _ in range(R):
        frontier=[w+(a,) for w in frontier for a in range(1,2*k+1)
                  if not w or (w[-1]-1)//2!=(a-1)//2 or w[-1]==a]
        out+=frontier
    return out

def actions(gens,ws):
    n=len(gens[0]); perms=[p for g in gens for p in (g,inverse(g))]
    out={():np.arange(n)}
    for w in ws[1:]:out[w]=perms[w[-1]-1][out[w[:-1]]]
    return out

def product_words(R):
    W=words(2,R)
    return [(a,b) for a in W for b in W if len(a)+len(b)<=R]

def metrics(gens,product=False):
    n=len(gens[0]); I=np.arange(n)
    if product:
        ws=words(2,4); A=actions(gens[:2],ws); B=actions(gens[2:],ws)
        values={w:A[w[0]][B[w[1]]] for w in product_words(4)}
        small=[v for w,v in values.items() if len(w[0])+len(w[1])<=2]
        nontriv=[v for w,v in values.items() if w!=((),())]
        ck(all(np.array_equal(a[b],b[a]) for a in gens[:2] for b in gens[2:]),"product cross relations")
    else:
        ws=words(2,4); values=actions(gens,ws)
        small=[v for w,v in values.items() if len(w)<=2]
        nontriv=[v for w,v in values.items() if w]
    maxfix=max(np.count_nonzero(v==I) for v in nontriv)
    bad=sum(len({int(v[x]) for v in small})!=len(small) for x in range(n))
    ck(all(np.array_equal(g[inverse(g)],I) for g in gens),"permutation inverses")
    return maxfix,bad,len(small),len(nontriv)

def cycle_lengths(p):
    seen=set();lens=[]
    for x in range(len(p)):
        if x in seen:continue
        y=x;ell=0
        while y not in seen:
            seen.add(y);ell+=1;y=int(p[y])
        lens.append(ell)
    return lens

def stress(name,gens,fields,product=False):
    n=len(gens[0]); I=np.eye(n,dtype=np.int64); O=np.zeros_like(I)
    maxfix,bad,ball,nt=metrics(gens,product)
    print(f"MODEL {name}: N={n}, max fixed/ N (length<=4)={maxfix}/{n}, bad radius-2 roots={bad}/{n}, ball words={ball}, tested nontrivial words={nt}")
    adj=sum((matperm(g)+matperm(inverse(g))) for g in gens)
    pairs=[("first",gens[0],gens[1])]
    if product:pairs += [("cross",gens[0],gens[2])]
    for p in fields:
        deficits=[n-rank(t*I-adj,p) for t in range(p)]
        checks["adjacency exact ranks"]+=p
        print(f"  F_{p} adjacency nullities t=0..{p-1}: {deficits}")
        for label,ga,gb in pairs:
            a,b=matperm(ga),matperm(gb); ab=a@b;ba=b@a
            cperm=ga[gb[inverse(ga)[inverse(gb)]]]
            c=matperm(cperm)
            ck(np.array_equal(ab,c@ba),"commutator identity")
            lengths=cycle_lengths(cperm)
            def nul(alpha,beta):
                alpha%=p;beta%=p
                if not beta:return n if not alpha else 0
                root=(-alpha)*pow(beta,-1,p)%p
                return sum(pow(root,L,p)==1 for L in lengths)
            ds=[]
            for s,t in itertools.product(range(p),repeat=2):
                # S=(s-1)ba+t ab=((s-1)I+t c)ba
                K=(s-1)*I+t*c
                null=n-rank(K,p)
                ck(null==nul(s-1,t),"2x2 Schur exact rank vs cycles")
                ds.append(null)
                if (s,t) in {(1,0),(0,1),(1,1)}:
                    AA=np.block([[I,a],[b,s*ba+t*ab]])
                    ck(rank(AA,p)==2*n-null,"2x2 direct block rank")
            dz=[]
            for z in range(p):
                K=(z+1)*I-c
                null=n-rank(K,p)
                ck(null==nul(z+1,-1),"3x3 Schur exact rank vs cycles")
                dz.append(null)
                if z in {0,1%p}:
                    M=np.block([[I,O,b],[O,I,a],[a,-b,z*ba]])
                    ck(rank(M,p)==3*n-null,"3x3 direct block rank")
            # Ignore the expected identically zero Schur specialization (1,0).
            nontriv=ds[:p]+ds[p+1:]
            print(f"    {label} A max nullity excluding (1,0)={max(nontriv)}/{n}; M nullities z=0..{p-1}: {dz}; commutator cycles={dict(sorted(Counter(lengths).items()))}")

def main():
    # Principal congruence subgroup images are finite p-groups.
    for p,m in [(2,3),(2,4),(3,3)]:
        G=group(p**m,p)
        q=len(G[0]); ck(q>1, "congruence nontrivial")
        x=q
        while x%p==0:x//=p
        ck(x==1,"congruence order a p-power")
        stress(f"congruence-p{p}-m{m}",G,(2,3,5,7))
    for l in (2,3,5,7):
        G=group(l,1,True)
        ck(len(G[0])==l*(l*l-1)//(1 if l==2 else 2),"PSL2 exact order")
        stress(f"PSL2-F{l}",G,(2,3,5,7))
    rng=random.Random(3301227)
    for n in (31,79,127):
        for rep in (0,1):
            G=[np.array(rng.sample(range(n),n)) for _ in range(2)]
            stress(f"random-N{n}-rep{rep}",G,(2,3,5,7))
    # Exact F2 x F2 product action, with a noncommuting first and second factor.
    for l,r in [(2,3),(3,3)]:
        A,B=group(l,1,True),group(r,1,True)
        n,m=len(A[0]),len(B[0]); ix=np.arange(n*m); x=ix//m;y=ix%m
        G=[g[x]*m+y for g in A]+[x*m+g[y] for g in B]
        stress(f"PSL2-F{l}xPSL2-F{r}",G,(2,3,5,7),True)
    print("CHECK COUNTS",dict(sorted(checks.items())))
    print("TOTAL EXACT RANK COMPUTATIONS",sum(v for k,v in checks.items() if "rank" in k))
    print("TOTAL CHECKS",sum(checks.values()))

if __name__=="__main__":main()
