"""Finite floating-point diagnostics for (R) and (S), independent of the LP proof."""
from itertools import product
import numpy as np
import platform
if not __debug__:raise RuntimeError("enable assertions")
SEED=20261220
rng=np.random.default_rng(SEED)
print("Python",platform.python_version(),"NumPy",np.__version__,"seed",SEED)
def star(M): return M.conj().T
def power(M,r):
    w,v=np.linalg.eigh(M)
    assert np.min(w)>-1e-11
    # All inputs in this regression have a gap above the exact nullspace.
    w[w<1e-12]=0
    return (v*w**r)@star(v)
def sr(X,r):
    t=np.linalg.eigvalsh(X)
    assert min(t)>-1e-11
    return np.log2(sum(t[t>1e-12]**r))/(1-r)
stats={}
def check(name,z):
    err=np.max(abs(z))
    stats[name]=max(stats.get(name,0.),float(err))
    assert err<5e-8,(name,z)
def gen(n):
    v=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return .2*np.eye(n)+v@star(v)/n
def run(n,q,r,p):
    N=q**n
    bits=int(np.log2(q))
    labels=list(product(range(q),repeat=n))
    dist=np.array([[sum(a!=b for a,b in zip(x,y)) for y in labels] for x in labels])
    # Rank-two, noncommuting factors. Near vertices use disjoint coordinate planes.
    dim=2*q
    A=[]
    for i in range(N):
        s=0
        for a in labels[i]:s^=a
        J=np.eye(dim)[:,2*s:2*s+2]
        A.append(J@gen(2)@star(J))
    A[0]*=0.
    for i,j in product(range(N),repeat=2):
        if dist[i,j]==1:check("orthogonal",A[i]@A[j])
    assert any(np.linalg.norm(x@y-y@x)>1e-4 for x in A for y in A)
    A=np.array(A)/sum(np.trace(power(x,r)).real for x in A)**(1/r)
    signs=np.array([[(-1)**((i&j).bit_count()) for j in range(N)] for i in range(N)])
    nu=(p/(q-1))**dist[0]*(1-p)**(n-dist[0])
    V=signs*np.sqrt(nu)
    Psi=np.array([np.outer(v,v) for v in V])
    H=sum(np.kron(a,x) for a,x in zip(A,Psi))
    K=np.trace(power(H,r)).real
    L=np.hstack([power(x,.5) for x in A])
    R=star(L)@L
    R/=np.trace(R)
    D=R*np.kron(dist==0,np.ones((dim,dim)))
    T=R*np.kron(V@V.T,np.ones((dim,dim)))
    expected=np.log2(N)-np.log2(K)/(r-1)
    check("ratio",np.log2(N)-sr(D,r)+sr(T,r)-expected)
    # Assemble the flag blocks separately and find the optimizing center.
    Ms=[]
    for u in range(N):
        M=sum(np.kron(A[x^u],Psi[x]) for x in range(N))/N
        Ms.append(M)
    C=[power(M,r) for M in Ms]
    t=sum(np.trace(m).real for m in C)
    check("trace",t-K*N**(1-r))
    C=[power(m/t,1-1/r) for m in C]
    for x in range(N):
        overlap=sum(np.trace(np.kron(A[x^u],Psi[x])@C[u]).real for u in range(N))
        check("radius",np.log2(overlap)/(1/r-1)-expected)
    if r==2:
        check("weighted-Gram",sum(np.trace(A[i]@A[j]).real*(V[i]@V[j])**2
                                  for i,j in product(range(N),repeat=2))-K)
for n,q in [(2,2),(3,2),(2,4)]:
    for p in [0.,.13,1-1/q]:
        for r in [1.25,1.5,2.,3.]:
            run(n,q,r,p)
print("36 examples, maximum errors",stats)
