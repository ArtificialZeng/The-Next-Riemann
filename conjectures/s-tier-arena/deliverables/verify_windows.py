"""Exact grid quadrature followed by a floating point observation.
Python standard library + numpy and scipy for initial root locations only.
The certificate consists of nonnegative interpolatory weights on adjacent pairs.
"""
from fractions import Fraction as F
from math import comb,prod,log,sqrt,exp,erf
import sys
import numpy as np
import scipy
from scipy.linalg import eigvalsh_tridiagonal

def weights(n,nodes):
    # Q is the monic product of node factors in ascending coefficient order.
    poly=[1]
    for a in nodes:
        poly=[i-a*j for i,j in zip([0]+poly,poly+[0])]
    # E X^r in integers scaled by 2^n, using the binomial factorial moments.
    moments=[]
    v=[1]
    for d in range(len(nodes)):
        moments.append(sum(v[j]*(1<<(n-j)) for j in range(d+1)))
        v=[0]+[j*v[j]+(n-j+1)*v[j-1] for j in range(1,len(v))]+[(n-d)*v[-1]]
    out={}
    for a in nodes:
        c=num=0
        for i in range(len(nodes)-1,-1,-1):
            c=poly[i+1]+a*c
            num+=c*moments[i]
        assert poly[0]+a*c==0
        out[a]=F(num,(1<<n)*prod(a-b for b in nodes if b!=a))
    assert sum(out.values())==1
    return out

def law(n,k):
    m=(k+1)//2
    assert k==2*m-1
    j=np.arange(1,m)
    roots=eigvalsh_tridiagonal(np.full(m,n/2.),-np.sqrt(j*(n+1-j))*.5)
    left=[int(np.floor(a)) for a in roots]
    for step in range(50):
        nodes=sorted(a+j for a in left for j in (0,1))
        assert nodes[0]>=0 and nodes[-1]<=n and len(set(nodes))==k+1
        w=weights(n,nodes)
        if min(w.values())>=0:
            assert all(w[a]==w.get(n-a,F(0)) for a in nodes)
            # independent check on the first and last requested moments
            for power in sorted(set([1,2,k-1,k])):
                assert sum(w[a]*a**power for a in nodes)==F(sum(comb(n,i)*i**power for i in range(n+1)),1<<n)
            return {i:q for i,q in w.items() if q},step
        left=[a+(w[a]<0)-(w[a+1]<0) for a in left]
    raise ValueError("no certificate")

def window(n,k,w):
    alpha=k/(2*n)
    b=.5-sqrt(alpha*(1-alpha))
    sigma=sqrt(b*(1-b))
    for x in (-1,0,1):
        p=b+x*sigma/sqrt(n)
        assert 0<p<.5
        terms=[log(q.numerator)-log(q.denominator)+i*log(2*p)+(n-i)*log(2*(1-p))
               for i,q in w.items()]
        yield sum(exp(a) for a in terms)

if __name__=="__main__":
    print("Python",sys.version.split()[0],"numpy",np.__version__,"scipy",scipy.__version__)
    print("k/n=1/4; exact paired nodes and weights; floating evaluations only")
    print("n   k  min-support pivot-rounds  L(-1)      L(0)       L(1)")
    for m in (4,8,16,32,64,128,256):
        k=2*m-1
        n=4*k
        w,step=law(n,k)
        print(n,k,min(w),step,*(f"{y:.8f}" for y in window(n,k,w)),flush=True)
    print("predicted limiting values",*(f"{(1+erf(x/sqrt(2)))/2:.8f}" for x in (-1,0,1)))
