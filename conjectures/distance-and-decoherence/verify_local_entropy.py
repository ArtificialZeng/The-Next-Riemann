"""Classical/quantum duality checks and certified anisotropic obstruction.
python3 verify_local_entropy.py   (requires numpy, python-flint, no -O)
"""
from itertools import product
import platform
import numpy as np
import flint
from flint import arb
if not __debug__:
    raise RuntimeError("enable assertions")
SEED=20261219
rng=np.random.default_rng(SEED)
print("Python",platform.python_version(),"NumPy",np.__version__,"flint",flint.__version__,"seed",SEED)
flint.ctx.prec=192
def H(probs):
    return sum(-t*t.log()/arb(2).log() for t in probs)
def H4(x):
    return H([1-x]+[x/3]*3)
a=arb(18928962491523)/10**14
b=arb(18928962491524)/10**14
assert H4(a)<1 and H4(b)>1
print("critical pure-state fraction enclosed",a,b)
w=arb(1)/100
s=arb(6)/5
z=arb(1)/500
weights=[1,z,z,z**w]
P=[x/sum(weights) for x in weights]
cost=P[1]+P[2]+w*P[3]
c=(-s).exp()
f=(-s*w).exp()
L=[(1+2*c+f)/4,(1-f)/4,(1-f)/4,(1-2*c+f)/4]
e=(1-c)/2
over=H(P)+H(L)-2
under=1-H([cost,1-cost])-H([e,1-e])
assert min(L)>0 and 0<cost<.5 and 0<e<.5
assert over>arb(64)/10000 and under>arb(70)/10000
print("anisotropic delta",cost,"binary flip",e)
print("H(P)+H(L)-2",over)
print("1-h(delta)-h(e)",under)
print("All remaining tests are floating-point diagnostics")
I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],dtype=complex)
Z=np.diag([1.,-1.]).astype(complex)
pauli=[I,X,Z,X@Z]
def dagger(M): return M.conj().T
def kron(ops):
    M=np.eye(1)
    for op in ops: M=np.kron(M,op)
    return M
def pure(v):
    v=v/np.linalg.norm(v)
    return np.outer(v,v.conj())
def S(A):
    l=np.linalg.eigvalsh(A)
    assert min(l)>-1e-12
    l=l[l>1e-15]
    return -np.dot(l,np.log2(l))
def trdist(A,B):
    return np.sum(abs(np.linalg.eigvalsh(A-B)))
def char(a,b): return (-1)**((a&b).bit_count())
def Hdist(i,j,q,n):
    return sum(((i//(q**k))%q)!=((j//(q**k))%q) for k in range(n))
worst={}
def check(k,v):
    err=float(np.max(np.abs(v)))
    worst[k]=max(worst.get(k,0),err)
    assert err<2e-10,(k,err)
def randstate(n):
    V=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return V@dagger(V)/np.linalg.norm(V)**2

def block_tests(q,n,r,p):
    N=q**n
    d=2
    dist=np.array([[Hdist(i,j,q,n) for j in range(N)] for i in range(N)])
    # Generic positive matrix supported on the prescribed blocks.
    B=randstate(N*r)
    mask=np.kron((dist>=d)|(dist==0),np.ones((r,r)))
    A=B*mask
    A=(A+np.eye(N*r))/(1+N*r)
    D=A*np.kron(dist==0,np.ones((r,r)))
    lam=1-q*p/(q-1)
    T=A*np.kron(lam**dist,np.ones((r,r)))
    signs=np.array([[char(i,j) for i in range(N)] for j in range(N)])
    us=np.repeat(signs,r,axis=1)
    flags=np.array([u[:,None]*A*u[None,:] for u in us])
    check("mean",np.mean(flags,axis=0)-D)
    for i in range(1,N):
        if dist[0,i]<d:
            check("low frequencies",np.tensordot(signs[i]/N,flags,axes=(0,0)))
    noise=(p/(q-1))**dist[0]*(1-p)**(n-dist[0])
    post=np.tensordot(noise,flags,axes=(0,0))
    check("noisy orbit",post-T)
    check("trace",trdist(post,D)-trdist(T,D))
    check("entropy",S(post)-S(T))
    # Opposite direction on a cq array, not necessarily a unitary orbit.
    states=[randstate(r) for _ in range(q)]
    W=[None]*N
    for i in range(N):
        parity=0
        for j in range(n): parity^=(i//q**j)%q
        W[i]=states[parity]/N
    W=np.array(W)
    F=np.kron(signs/np.sqrt(N),np.eye(r))
    def blocks(W):return np.einsum("ij,ikl->ikjl",np.eye(N),W).reshape(N*r,N*r)
    M=F@blocks(W)@dagger(F)
    check("band",M*(1-mask))
    out=np.array([np.tensordot(noise,W[np.arange(N)^i],axes=(0,0)) for i in range(N)])
    check("reverse",F@blocks(out)@dagger(F)-M*np.kron(lam**dist,np.ones((r,r))))
    check("conditional",S(M*np.kron(dist==0,np.ones((r,r))))-S(W.sum(0))-np.log2(N))
    # Extremal mixed records recovered via block spectral resolution.
    eig,Ev=np.linalg.eigh(A)
    L=(np.sqrt(np.maximum(eig,0))[:,None]*dagger(Ev))
    states=[L[:,i*r:(i+1)*r]@dagger(L[:,i*r:(i+1)*r]) for i in range(N)]
    prob=np.array([np.trace(x).real for x in states])
    for i in range(N):
        for j in range(i):
            if dist[i,j]<d: check("orthogonal",states[i]@states[j])
    sig=[pure(np.array([char(i,j) for j in range(N)])*np.sqrt(noise)) for i in range(N)]
    Y=sum(np.kron(x,s) for x,s in zip(states,sig))
    check("conditional record",S(D)-S(T)+S(Y)+np.dot(prob,np.log2(prob))-sum(t*S(x/t) for t,x in zip(prob,states)))

def bell(p):
    # Two sites. Conditional record for pair of symbols is a qubit.
    r=2
    ops=[kron(pair) for pair in product(pauli,repeat=2)]
    ref=[randstate(r) for _ in range(4)]
    W=np.array([ref[i^j]/16 for i in range(4) for j in range(4)])
    # A1,A2 then B1,B2, then E
    Bs=[pure(u.reshape(-1)) for u in ops]
    def encode(W):return sum(np.kron(b,x) for b,x in zip(Bs,W))
    A=encode(W)
    def ptr(M,subdims,keep):
        sizes=list(subdims)
        V=M.reshape(sizes+sizes)
        for i in reversed(range(len(sizes))):
            if i not in keep:
                V=np.trace(V,axis1=i,axis2=i+len(sizes))
                sizes.pop(i)
        d=np.prod(sizes)
        return V.reshape((d,d))
    B=ptr(A,[2,2,2,2,r],{2,3,4})
    for i in [0,1]:
        check("Bell local",ptr(A,[2,2,2,2,r],{i,2,3,4})-np.kron(I/2,B))
    flip=np.array([(1-p)**(2-Hdist(0,i,4,2))*(p/3)**Hdist(0,i,4,2) for i in range(16)])
    Wp=np.array([np.tensordot(flip,W[np.arange(16)^i],axes=(0,0)) for i in range(16)])
    us=[np.kron(o,np.eye(4*r)) for o in ops]
    T=sum(f*u@A@dagger(u) for f,u in zip(flip,us))
    check("Bell convolution",T-encode(Wp))
    check("Bell shift",S(T)-S(B)-sum(S(x) for x in Wp)+S(W.sum(0))+2)
    # Other direction on a non-Bell-diagonal input with traceless high-weight terms.
    R=randstate(4*r)
    R=R.reshape(2,2,r,2,2,r)
    def cut(R,i):
        tmp=np.trace(R,axis1=i,axis2=i+3).reshape(4,4)
        return np.kron(I/2,tmp).reshape(2,2,r,2,2,r).transpose(
            (0,1,2,3,4,5) if i==0 else (1,0,2,4,3,5))
    R=R-cut(R,0)
    R=R-cut(R,1)
    R=R.reshape(4*r,4*r)/8+np.eye(4*r)/(4*r)
    assert np.linalg.eigvalsh(R).min()>0
    U=[np.kron(o,np.eye(r)) for o in ops]
    word=np.array([u@R@dagger(u)/16 for u in U])
    for i in [0,1]:
        for a in range(4):
            check("Pauli marginal",sum(word[j] for j in range(16) if (j//4**i)%4==a)-np.eye(4*r)/(16*r))
    T=sum(v*x*16 for v,x in zip(flip,word))
    Wp=np.array([np.tensordot(flip,word[np.arange(16)^i],axes=(0,0)) for i in range(16)])
    check("Pauli shift",sum(S(x) for x in Wp)-S(word.sum(0))-S(T)+np.log2(r)-2)
for p in [.0,.03,.19,.34]:
    block_tests(2,3,2,p)
    block_tests(4,2,2,p)
    bell(p)
print("max absolute errors",worst)
