"""Stress tests of (1) and finite amplification (5). Run with Python - no -O.
Numerics select candidates. --replay checks the exported exact witnesses with Arb.
Dependencies: numpy, scipy, python-flint. No external files needed to run a search.
"""
import argparse
import itertools
import json
import math
import platform
from pathlib import Path
import numpy as np
import scipy
from scipy.optimize import brentq
from scipy.special import xlogy
import flint
from flint import arb, acb, acb_mat
SEED = 20261218
B = 10**12
U = 10**11
EV = 10**14
LN2 = np.log(2)
here = Path(__file__).resolve().parent
wfile = here / 'witnesses_04.json'
dag = lambda a: a.conj().swapaxes(-1,-2)
dist = lambda xs: np.array([[(int(x)^int(y)).bit_count() for y in xs] for x in xs])
entropy = lambda v: float(-xlogy(v, v).sum()/LN2)
h = lambda x: entropy(np.array([x,1-x]))
def check_lemma():
    rng = np.random.default_rng(SEED)
    err = {}
    def check(k,e):
        err[k] = max(err.get(k,0.), float(e))
        assert e < 3e-9,(k,e)
    def eq(k,a,b): check(k,np.max(np.abs(a-b)))
    def psd(k,a): check(k,-np.linalg.eigvalsh(a)[0])
    def case(xs,d,V,p,example=False):
        p = p/p.sum()
        q = np.sqrt(p)
        F = np.diag(q)
        L = (q[:,None]*V).T
        rho = dag(L)@L
        D=dist(xs)
        eq("band",rho*(D<d), F@F)
        lam,E=np.linalg.eigh(rho)
        # The three-point example has exact rank two. Drop its known
        # zero mode before taking a square root of a roundoff-sized eigenvalue.
        if example:
            assert abs(lam[0])<2e-15
            lam[0]=0.
        A=(E*np.sqrt(np.maximum(lam,0)))@dag(E)
        eq("root", A@A,rho)
        # PGM from a separate SVD of the column synthesis matrix.
        _,s,W=np.linalg.svd(L,full_matrices=False)
        eq("PGM", abs((dag(W)*s)@W)**2,abs(A)**2)
        near=2*D<d
        if example:
            T=near*A
            W=T-F
            inv=np.diag(1/q)
            gap=abs(np.trace(W@A@W@inv).real-np.vdot(W,A@inv@T-A).real)
            print("old equality gap (P=1:3:6)",gap)
            assert gap>1e-7
        for i,row in enumerate(near):
            N=np.where(row)[0]
            j=list(N).index(i)
            S=A[row][:,row]
            C=A[row][:,~row]
            H=F[row][:,row]
            eq("compression",S@S+C@dag(C),H@H)
            psd("S",S)
            psd("F-S",H-S)
            R=np.diag(1/np.sqrt(q[row]))
            T=R@S@R
            psd("T-TT",T-T@T)
            Y=S@np.diag(1/q[row])@S
            psd("S-SiS",S-Y)
            eq("center",q[i]*Y[j,j], np.sum(abs(A[i,row])**2*q[i]/q[row]))
        a=abs(A)**2
        r=a[~near].sum()
        M=(D*a).sum()
        t=(q*A.diagonal()).sum().real
        y=(a*near*q[:,None]/q[None,:]).sum()
        check("center sum",y-t)
        check("AMGM",1-r-y)
        eq("HS",np.linalg.norm(A-F)**2,2-2*t)
        check("error->HS",a[D>0].sum()-(2-2*t))
        check("HS->2r",2-2*t-2*r)
        check("2r->4M/d",2*r-4*M/d)
    case([0,1,14],3,np.array([[1.,0],[0,1],[1/np.sqrt(2)]*2]),np.array([1.,3.,6.]),True)
    for _ in range(240):
        n,d,m=int(rng.integers(6,10)),int(rng.integers(3,6)),int(rng.integers(5,19))
        xs=rng.choice(2**n,m,replace=False)
        edges=np.argwhere(np.triu(dist(xs)>=d,1))
        V=np.eye(m,m+len(edges),dtype=complex)
        for j,(a,b) in enumerate(edges):
            V[[a,b],m+j]=rng.normal(size=2)+1j*rng.normal(size=2)
        V/=np.linalg.norm(V,axis=1,keepdims=True)
        case(xs,d,V,np.exp(rng.uniform(-6,6,m)))
    print("241 lemma cases, largest errors",json.dumps(err,sort_keys=True))

# Rows are Gaussian integers represented by pairs. Inner product linear in first row.
def dot(v,w):
    return (sum(a*c+b*d for (a,b),(c,d) in zip(v,w)),
            sum(b*c-a*d for (a,b),(c,d) in zip(v,w)))
def orth(rows):
    G=[]
    for v in rows:
        for w in G:
            r=dot(w,w)[0]
            s,t=dot(v,w)
            v=[(r*a-s*c+t*d,r*b-t*c-s*d) for (a,b),(c,d) in zip(v,w)]
            g=math.gcd(*(i for z in v for i in z))
            assert g>0
            v=[(a//g,b//g) for a,b in v]
        G.append(v)
    return G
def integers(V,scale=1):
    return [[(round(float(z.real)*scale),round(float(z.imag)*scale)) for z in row] for row in V]
def rationalize(V):
    return sum([orth(integers(frame,10**7)) for frame in V.reshape(-1,4,4)],[])
def normalized(rows):
    vals=np.array([[complex(a,b) for a,b in row] for row in rows])
    return vals/np.linalg.norm(vals,axis=1,keepdims=True)
def support(rows):
    return np.array([[dot(v,w)!=(0,0) for w in rows] for v in rows])
def fixed_bases():
    I=np.eye(2)
    X=np.array([[0,1],[1,0]])
    Y=np.array([[0,-1j],[1j,0]])
    Z=np.diag([1,-1])
    k=np.kron
    square=[[k(X,I),k(I,X),k(X,X)],[k(I,Z),k(Z,I),k(Z,Z)],[k(X,Z),k(Z,X),k(Y,Y)]]
    mub=[[k(a,I),k(I,a)] for a in [X,Y,Z]]+[[k(X,Y),k(Y,Z)],[k(X,Z),k(Y,X)]]
    def joint(pair):
        A,B=pair[:2]
        assert np.all(A@B==B@A)
        frame=[]
        for s,t in itertools.product([-1,1],repeat=2):
            pr=(np.eye(4)+s*A)@(np.eye(4)+t*B)
            frame.append(pr[:,np.flatnonzero(np.diag(pr))[0]])
        rows=integers(frame)
        assert np.array_equal(support(rows),np.eye(4,dtype=bool))
        return rows
    bases=[joint(pair) for pair in mub]
    for A,B in itertools.combinations(bases,2):
        assert np.allclose(abs(normalized(A)@dag(normalized(B)))**2,.25)
    return {'MUB':bases, 'square':[joint(pair) for pair in square+list(zip(*square))]}
def labels(b):
    if b!=8: return list(range(1<<b))
    code=[sum((((i&u).bit_count()+v)%2)<<i for i in range(8)) for u in range(8) for v in range(2)]
    assert np.min(dist(code)+8*np.eye(16))==4
    return sorted(code+[x^1 for x in code])
def state(V,K):
    return (V@dag(V))*K
def objective(V,K):
    return entropy(np.maximum(np.linalg.eigvalsh(state(V,K)),0.))
def descend(V,K,limit=35):
    # Product of U(4), embedded real Hilbert-Schmidt metric and polar retraction.
    step=4.
    first=objective(V,K)
    value=first
    for _ in range(limit):
        a,L=np.linalg.eigh(state(V,K))
        G=-(L*((np.log(np.maximum(a,1e-16))+1)/LN2))@dag(L)
        Z=(2*((K*G)@V)).reshape(-1,4,4)
        W=V.reshape(-1,4,4)
        grad=Z-.5*(Z@dag(W)+W@dag(Z))@W
        norm2=np.vdot(grad,grad).real
        if norm2<1e-20: break
        for trial in range(20):
            A,_,B=np.linalg.svd(W-step*grad)
            X=(A@B).reshape(-1,4)
            new=objective(X,K)
            if new<=value-1e-4*step*norm2:
                V,value=X,new
                step*=1.35
                break
            step*=.5
        else: break
    assert value<=first+1e-11
    return V, first-value
def scaled(P,D,ok,z,b):
    K=(z**D)*ok
    u=np.ones_like(P)
    for _ in range(300):
        r=u*(K@(P*u))
        if np.max(abs(r-1))<5e-14: break
        u/=np.sqrt(r)
    assert np.max(abs(r-1))<1e-10
    Q=np.outer(P*u,P*u)*K
    d=(Q*D).sum()/b
    if not 0.00001<d<.499999: return None
    dp=math.ceil((d+1e-9)*B)
    delta=dp/B
    pp=round(B*brentq(lambda p:h(p)+h(delta)-1,0,.5,xtol=1e-15))
    p=pp/B
    K=np.sqrt(np.outer(P,P))*(1-2*p)**D
    J=2*P@np.log2(u)+b*delta*np.log2(z)-np.log2(Q.sum())
    return dp,pp,u,K,J-b*max(0.,1-h(delta)-h(p))


def search():
    rng=np.random.default_rng(SEED+1)
    fixed=fixed_bases()
    retained=[]
    for b in [4,5,6,8]:
        for name in ['MUB','square','opt']:
            best=interior=None
            n=0
            for ij in range(12):
                xs=labels(b)
                if ij%3: xs=list(map(int,rng.permutation(xs)))
                m=len(xs)
                D=dist(xs)
                weights=([1]*m if ij%4==0 else
                         list(map(int,1+np.rint(np.exp(rng.uniform(0,[1,1,3,6][ij%4],m))))))
                P=np.array(weights)/sum(weights)
                if name=='opt':
                    W=rng.standard_normal((m//4,4,4))+1j*rng.standard_normal((m//4,4,4))
                    V=np.linalg.qr(W)[0].reshape(-1,4)
                    ok=(np.arange(m)[:,None]//4!=np.arange(m)[None,:]//4)|np.eye(m,dtype=bool)
                else:
                    bases=fixed[name]
                    order=rng.permutation(len(bases))
                    rows=sum([[bases[order[i%len(bases)]][j] for j in rng.permutation(4)]
                              for i in range(m//4)],[])
                    ok=support(rows)
                    V=normalized(rows)
                for zn in [7,19,37,56,76,92,99]:
                    z=zn/100
                    out=scaled(P,D,ok,z,b)
                    if not out: continue
                    dp,pp,u,K,bound=out
                    if name=='opt':
                        X,gain=descend(V,K)
                        rows=rationalize(X)
                        # Extra orthogonality would change the graph; rescale if necessary.
                        actual=support(rows)
                        assert np.all(~actual|ok)
                        if not np.array_equal(ok,actual):
                            out=scaled(P,D,actual,z,b)
                            if not out: continue
                            dp,pp,u,K,bound=out
                    else: gain=0.
                    score=bound-objective(normalized(rows),K)
                    n+=1
                    point=dict(family=name,b=b,xs=xs,weights=weights,rows=rows,
                               zn=zn,dp=dp,pp=pp,u=[round(float(t)*U) for t in u],
                               scan_gap=float(score),gain=float(gain))
                    if best is None or score>best['scan_gap']:
                        best=point
                    if .08<=dp/B<=.25 and (interior is None or score>interior['scan_gap']):
                        interior=point.copy()
            best['cases']=n
            print("scan",b,name,n,best['scan_gap'],"drop",best['gain'],flush=True)
            retained.append(best)
            assert interior is not None
            interior['interior']=True
            retained.append(interior)
    return retained

def lg(t): return t.log()/arb(2).log()
def ha(t): return -t*lg(t)-(1-t)*lg(1-t)
def sqnorm(V):
    return sum(abs(V[i,j])**2 for i in range(V.nrows()) for j in range(V.ncols())).sqrt()

def certify_entropy(rows,gram,P,D,p):
    # Exact inputs. Validate the approximate eigensystem using its residual
    # and distance from the unitary group, then use ordered Weyl perturbation.
    m=len(P)
    norm=[gram[i][i][0] for i in range(m)]
    assert all(t>0 for t in norm)
    coeff=[(P[i]/norm[i]).sqrt() for i in range(m)]
    R=acb_mat([[coeff[i]*coeff[j]*acb(*gram[i][j])*(1-2*p)**int(D[i,j])
                for j in range(m)] for i in range(m)])
    lam,E=np.linalg.eigh(np.array([[complex(R[i,j]) for j in range(m)] for i in range(m)]))
    l=[round(float(t)*EV) for t in lam]
    assert l==sorted(l) and max(map(abs,l))<=EV+10
    e=acb_mat([[acb(round(float(y.real)*EV),round(float(y.imag)*EV))/EV
                for y in r] for r in E])
    one=acb_mat([[int(i==j) for i in range(m)] for j in range(m)])
    el=acb_mat([[e[i,j]*l[j]/EV for j in range(m)] for i in range(m)])
    a=sqnorm(e.conjugate().transpose()*e-one)
    residual=sqnorm(R*e-el)
    eps=arb(1)/10**10
    assert residual+3*a<eps
    low=arb(0)
    high=arb(0)
    for t in l:
        x=arb(t)/EV
        if x>2*eps:
            r=x+arb(0,"1e-10")
            low-=r*lg(r)
            high-=r*lg(r)
        else:
            assert x > -2*eps
            high-=3*eps*lg(3*eps)
    return low,high,residual+3*a

def certify(w):
    flint.ctx.prec=180
    rows=w['rows']
    b=w['b']
    xs=w['xs']
    m=len(xs)
    assert len(set(xs))==m==len(rows)==len(w['weights'])==len(w['u'])
    assert all(0<=x<1<<b for x in xs) and all(len(r)==4 for r in rows)
    assert min(w['weights'])>0 and min(w['u'])>0
    P=[arb(t)/sum(w['weights']) for t in w['weights']]
    u=[arb(t)/U for t in w['u']]
    p,delta,z=arb(w['pp'])/B,arb(w['dp'])/B,arb(w['zn'])/100
    assert 0<p<.5 and 0<delta<.5 and 0<z<1
    D=dist(xs)
    gram=[[dot(v,w) for w in rows] for v in rows]
    ok=[[t!=(0,0) for t in row] for row in gram]
    # Count orthogonal near pairs and nonreal Bargmann invariants exactly.
    near=[sum(int(D[i,j]==k and not ok[i][j]) for i,j in itertools.combinations(range(m),2))
          for k in (1,2)]
    loops=0
    for i,j,k in itertools.combinations(range(m),3):
        a,b0=gram[i][j]
        c,d=gram[j][k]
        e,f=gram[k][i]
        loops+=int((a*c-b0*d)*f+(a*d+b0*c)*e!=0)
    if w['family']=='opt':
        assert all(not ok[i][j] for i,j in itertools.combinations(range(m),2) if i//4==j//4)
    # Evaluate the Gibbs dual lower bound and a feasible primal upper bound.
    L=[lg(t) for t in u]
    v=[P[i]*u[i] for i in range(m)]
    off=[arb(0) for i in range(m)]
    cost=arb(0)
    for i,j in itertools.combinations(range(m),2):
        if ok[i][j]:
            distij=int(D[i,j])
            mass=v[i]*v[j]*z**distij
            off[i]+=mass
            off[j]+=mass
            cost+=2*distij*mass
    diag=[P[i]-off[i] for i in range(m)]
    assert all(t>0 for t in diag) and cost<=delta*b
    normalizer=sum(off)+sum(t*t for t in v)
    jl=2*sum(a*t for a,t in zip(P,L))+b*delta*lg(z)-lg(normalizer)
    jh=2*sum(a*t for a,t in zip(off,L))+cost*lg(z)+sum(a*lg(a/(t*t)) for a,t in zip(diag,P))
    assert jh-jl<arb(1)/10**6
    sl,sh,r=certify_entropy(rows,gram,P,D,p)
    g=1-ha(p)-ha(delta)
    if g>0: penalty=b*g
    elif g<0: penalty=arb(0)
    else: raise ValueError("increase precision")
    lo,hi=jl-sh-penalty,jh-sl-penalty
    decision="VIOLATION" if lo>0 else "negative" if hi<0 else "undecided"
    print("CERT",b,w['family'],'interior' if w.get('interior') else 'overall',
          "N",m,"zero(1,2)",near,"nonreal",loops,
          "delta",w['dp']/B,"p",w['pp']/B,"status",decision)
    print("  J_lo",jl,"J_hi",jh,"eig_error_bound",r)
    print("  S_lo",sl,"S_hi",sh,"penalty",penalty)
    print("  gap_lo",lo,"gap_hi",hi,flush=True)
    return decision
def main():
    if not __debug__: raise RuntimeError("assertions are required")
    parser=argparse.ArgumentParser()
    parser.add_argument("--replay",action="store_true")
    args=parser.parse_args()
    print(platform.python_version(),np.__version__,scipy.__version__,flint.__version__,SEED)
    check_lemma()
    if args.replay:
        retained=json.loads(wfile.read_text())
    else:
        retained=search()
        wfile.write_text(json.dumps(retained,separators=(',',':'))+'\n')
    print("decisions", [certify(t) for t in retained])
if __name__=="__main__": main()
