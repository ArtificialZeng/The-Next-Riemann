"""Exact arithmetic for the unique cubic root kernel, Python 3.10+, no packages."""
from math import isqrt
from itertools import combinations
from fractions import Fraction as F

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def projected_residual(gram,b,energy):
    # Orthogonal projection, including exact dependencies.
    m=len(b)
    A=[[F(x) for x in row]+[F(t)] for row,t in zip(gram,b)]
    rank=0
    for i in range(m):
        if A[i][i]==0:
            assert not any(A[i])
            continue
        rank+=1
        assert A[i][i]>0
        A[i]=[x/A[i][i] for x in A[i]]
        for j in range(m):
            if j!=i:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    value=1-sum(t*row[-1] for t,row in zip(b,A))/energy
    assert 0<=value<=1
    return rank,value

def norm_sq_bounds(K,p):
    # tr(G^k)/tr(G^(k-1)) <= largest eigenvalue <= tr(G^k)^(1/k).
    # Exact alternative via fraction-free elimination on integer multiples of tI-G.
    if p>67:return ('-','-')
    G=[[dot(a,b) for b in K] for a in K]
    def positive(t):
        A=[[t*(i==j)-10**6*x for j,x in enumerate(r)] for i,r in enumerate(G)]
        den=1
        while A:
            pivot=A[0][0]
            if pivot<=0:return False
            A=[[(pivot*x-r[0]*y)//den for x,y in zip(r[1:],A[0][1:])] for r in A[1:]]
            den=pivot
        return True
    lo,hi=0,10**6*(p*p+1)
    while hi-lo>1:
        t=(lo+hi)//2
        if positive(t):hi=t
        else:lo=t
    assert not positive(lo) and positive(hi)
    return F(lo,10**6*p),F(hi,10**6*p)

def data(p):
    assert p>3 and all(p%d for d in range(2,isqrt(p)+1))
    sq={i*i%p for i in range(1,p)}
    H=[0]+[1 if i in sq else -1 for i in range(1,p)]
    K=[]
    for x in range(p):
        count=[0]*p
        val=[0]*p
        for w in range(p):
            y=(-w**3-x*w)%p
            count[y]+=1
            val[y]=H[w]
            assert (4*x**3+27*y*y-(x+3*w*w)**2*(4*x+3*w*w))%p==0
        q=[]
        for y,t in enumerate(count):
            D=(-4*x**3-27*y*y)%p
            assert (D!=0 and t==1)==(H[D]==-1)
            q.append(val[y] if D and t==1 else 0)
        K.append(q)
    mass=sum(dot(row,row) for row in K)
    assert mass*2==(p-1)**2 and sum(map(sum,K))==0
    def masks(rows):
        return [(sum(1<<i for i,x in enumerate(row) if x==1),
                 sum(1<<i for i,x in enumerate(row) if x==-1)) for row in rows]
    def gram(rows,side):
        bits=masks(rows)
        bound=36 if side==3 else 45
        high=0; exceptional=0
        for i,j in combinations(range(1,p),2):
            a,b=bits[i];c,d=bits[j]
            t=((a&c)|(b&d)).bit_count()-((a&d)|(b&c)).bit_count()
            if pow(i,side,p)==pow(j,side,p):
                exceptional+=1
                assert t==(1 if side==3 else H[p-1])*((a|b).bit_count())
            else:
                high=max(high,abs(t))
                assert t*t<=bound*bound*p
        return high,exceptional
    row=gram(K,3)
    col=gram(list(zip(*K)),2)
    # Project onto a fixed dictionary. The last two entries deliberately duplicate
    # an earlier one, once exactly up to sign, once off an exceptional line.
    m=9
    G=[[0]*m for _ in range(m)]
    b=[0]*m
    # Check the full degree-one projection using finite Radon energies.
    rad=[[0]*p for _ in range(p+1)] if p<=67 else None
    for x in range(p):
        xx=x*x
        for y in range(p):
            z=K[x][y]
            a=x-y
            W=(1,H[a%p],H[(x+y+1)%p],H[(x*y+1)%p],H[(xx+y)%p],
               H[(x+y*y)%p],H[(xx+x*y+y*y+1)%p],H[(2*a)%p],H[(a*xx)%p])
            for i,t in enumerate(W):
                b[i]+=z*t
                for j,u in enumerate(W[:i+1]):
                    G[i][j]+=t*u
            if rad is not None and z:
                for h in range(p):
                    rad[h][(y+h*x)%p]+=z
                rad[p][x]+=z
    for i in range(m):
        for j in range(i):G[j][i]=G[i][j]
    rank,res=projected_residual(G,b,mass)
    assert rank<=8 and b[7]==H[2]*b[1]
    fixed=res
    # Exact unrestricted projection using one ridge family for each direction.
    if rad is not None:
        assert [dot(H,H[j:]+H[:j]) for j in range(p)]==[p-1]+[-1]*(p-1)
        energy=sum(dot(r,r) for r in rad)
        assert energy==p*mass
        full=str(1-F(energy,p*mass))
    else:full='-'
    print(p,mass,*row,*col,rank,fixed,full,*norm_sq_bounds(K,p))
if __name__=='__main__':
    print('p mass max_row_gram exceptional_row_pairs max_col_gram exceptional_col_pairs',
          'fixed_rank fixed_residual full_linear_residual norm2_over_p_lo norm2_over_p_hi (-=not run)')
    for p in (5,7,11,13,17,19,29,31,43,61,67,101,127,193,251,383,509,769,1009):
        data(p)
