"""Exact supporting calibrations for ACR, not a proof of the conjecture."""
from fractions import Fraction as Q
from collections import Counter
import itertools, math, random
C=Counter()
def ck(key,cond):
    assert cond,key
    C[key]+=1
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sc(k,x):return tuple(k*a for a in x)
def matmul(A,B):
    return [[dot(row,col) for col in zip(*B)] for row in A]
def tr(A):return [list(x) for x in zip(*A)]
def det(A):
    A=[list(map(Q,row)) for row in A];n=len(A);out=Q(1)
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return Q(0)
        if i!=j:A[i],A[j]=A[j],A[i];out=-out
        x=A[j][j];out*=x
        for i in range(j+1,n):
            c=A[i][j]/x
            for k in range(j+1,n):A[i][k]-=c*A[j][k]
            A[i][j]=0
    return out
def cov(A,B,weights):
    n=len(A[0])
    return [[sum(w*x[i]*y[j] for x,y,w in zip(A,B,weights)) for j in range(n)] for i in range(n)]
def I(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def unit(u):
    r=dot(u,u);d=1+r
    return tuple(Q(2*x,d) for x in u)+(Q(1-r,d),)
rng=random.Random(344417)

# Exact general covariance / Jacobian lemma. Rational unit vectors from stereographic charts.
for n in range(2,8):
    axes=[]
    for i in range(n):
        v=tuple(Q(i==j) for j in range(n));axes += [v,sc(-1,v)]
    weights=[Q(1,2*n)]*(2*n)
    for rep in range(35):
        A=[unit(tuple(rng.randint(-3,3) for _ in range(n-1))) for _ in range(2*n+3)]
        B=[sc(Q(rng.randint(0,8),8),unit(tuple(rng.randint(-3,3) for _ in range(n-1)))) for _ in A]
        raw=[rng.randint(1,7) for _ in A];mu=[Q(x,sum(raw)) for x in raw]
        H,K,T=cov(A,A,mu),cov(B,B,mu),cov(A,B,mu)
        h,k,c=det(H),det(K),det(T)
        ck('rational unit vectors',all(dot(v,v)==1 for v in A))
        ck('covariance Schur determinant',0<=c*c<=h*k)
        ck('trace one determinant budget',0<=h<=Q(1,n**n) and 0<=k<=Q(1,n**n))
        ck('ACR Jacobian square',n**(2*n)*c*c<=1)
        if c*c*n**(2*n)==1:
            J=[[n*x for x in row] for row in T];ck('rigid equality orthogonal',matmul(tr(J),J)==I(n))
    # equality under every signed cyclic permutation; exact finite isotropic measure
    for shift in range(n):
        for signs in itertools.product((-1,1),repeat=n):
            B=[tuple(signs[j]*v[(j+shift)%n] for j in range(n)) for v in axes]
            T=cov(axes,B,weights)
            J=[[n*x for x in row] for row in T]
            ck('isotropic equality determinant one',abs(det(J))==1)
            ck('isotropic equality orthogonal',matmul(tr(J),J)==I(n))
    # Actual directional ray witness for finite convex cube.
    for rep in range(50):
        x=tuple(Q(rng.randint(-9,9),10) for _ in range(n))
        v=unit(tuple(rng.randint(-3,3) for _ in range(n-1)))
        t=min((xi+1)/vi if vi>0 else (xi-1)/vi for xi,vi in zip(x,v) if vi)
        b=add(x,sc(-t,v))
        ck('finite action escape ray',all(abs(z)<=1 for z in b) and any(abs(z)==1 for z in b))
        ck('finite action ray realizes support',dot(add(x,sc(-1,b)),add(x,sc(-1,b)))==t*t and t+dot(b,v)==dot(x,v))
        for _ in range(3):
            z=list(Q(rng.randint(-10,10),10) for _ in range(n));z[rng.randrange(n)]=rng.choice((-1,1));z=tuple(z)
            diff=add(x,sc(-1,z))
            ck('linear support lower bound',dot(diff,diff)>=dot(v,diff)**2)
        H=cov(axes,axes,weights)
        ck('Euclidean calibrated retraction identity',tuple(n*dot(row,x) for row in H)==x)
# Traditional BCG determinant factor, exact grid of all compositions.
def comps(k,n):
    if n==1:
        if k>=1:yield (k,)
    else:
        for i in range(1,k-n+2):
            for tail in comps(k-i,n-1):yield (i,)+tail
for n in range(3,8):
    L=18
    for a in comps(L,n):
        left=(n-1)**(2*n)*L**n*math.prod(a)
        right=n**n*math.prod((L-x)**2 for x in a)
        ck('BCG Hessian determinant inequality',left<=right)
        ck('BCG equality exactly isotropic',(left==right)==(min(a)==max(a)))
# Strict n=2 wrong-normalization model
for m in range(2,31):
    # cos and sin rational angle with parameter 1/m, excluding cos=sin (none rational)
    co=Q(m*m-1,m*m+1);si=Q(2*m,m*m+1)
    ck('H2 wrong BCG strict overbudget',1/(2*co*si)>1)
    H=[[co*co,0],[0,si*si]]
    # C determinant squared = cos² sin²/4, no irrational calculation needed.
    ck('H2 explicit covariance ratio',co*co*si*si/(4*((1-H[0][0])*(1-H[1][1]))**2)>1)
# Real hyperbolic algebra: normalized null vectors and rational boosts.
def lor(a,b):return -a[0]*b[0]+dot(a[1:],b[1:])
def boost(v,c,s):return (c*v[0]+s*v[1],s*v[0]+c*v[1])+tuple(v[2:])
for n in range(2,7):
    o=(Q(1),)+(Q(0),)*n
    for rep in range(100):
        z=unit(tuple(rng.randint(-4,4) for _ in range(n-1)))
        w=unit(tuple(rng.randint(-4,4) for _ in range(n-1)))
        ell=(Q(1),)+z;ell2=(Q(1),)+w
        j=Q(rng.randint(2,13),rng.randint(1,7))
        c=(j+1/j)/2;s=(j-1/j)/2
        y=boost(o,c,s);g=boost(ell,c,s);g2=boost(ell2,c,s)
        a=g[0];b=g2[0];L=sc(1/a,g);M=sc(1/b,g2)
        ck('future timelike boost',lor(y,y)==-1 and a>0 and b>0)
        ck('normalized null preservation',lor(L,L)==lor(M,M)==0)
        ck('visual density scale',-lor(y,L)==1/a)
        # exp(A)=visual distance squared proportional to −Lorentz product
        if z!=w:
            ck('cross-ratio kernel multiplicative gauge',lor(L,M)*a*b==lor(ell,ell2))
        u=Q(rng.randint(1,5),rng.randint(1,6))
        # Objective exp(b−nu) times boundary density change is invariant.
        for k in (n,n+1):
            changed=(1/a)*(u/a)**(-k)*(1/a)**(k-1)
            ck('hyperbolic action objective gauge',changed==u**(-k))
# Abstract additive cross-ratio gauge identification.
for rep in range(300):
    N=6
    v=[Q(rng.randint(-9,9),rng.randint(1,7)) for _ in range(N)]
    A=[[Q(0)]*N for _ in range(N)]
    for i in range(N):
        for j in range(i):
            A[i][j]=A[j][i]=Q(rng.randint(-10,10),rng.randint(1,7))
    B=[[A[i][j]+v[i]+v[j] for j in range(N)] for i in range(N)]
    for a,b,c,d in itertools.permutations(range(N),4):
        ck('additive cross-ratio gauge',B[a][c]+B[b][d]-B[a][b]-B[c][d]==A[a][c]+A[b][d]-A[a][b]-A[c][d])
    D=lambda i,j:B[i][j]-A[i][j]
    for i in range(N):
        a,b=[j for j in range(N) if j!=i][:2]
        ck('unique gauge reconstruction',(D(i,a)+D(i,b)-D(a,b))/2==v[i])
# Finite-to-ideal extension on cube, using affine Euclidean Busemann directions
for n in range(2,8):
    for rep in range(100):
        x=tuple(Q(rng.randint(-8,8),10) for _ in range(n))
        u=unit(tuple(rng.randint(-4,4) for _ in range(n-1)))
        t=min((1-xi)/vi if vi>0 else (-1-xi)/vi for xi,vi in zip(x,u) if vi)
        b=add(x,sc(t,u))
        ck('finite-to-ideal exact exit equality',any(abs(z)==1 for z in b) and all(abs(z)<=1 for z in b) and t-dot(u,b)==-dot(u,x))
# Spherical cap comparison; cos² r + sin² r dot ≥ dot.
for a in range(1,41):
    co=Q(a,41)
    for j in range(-40,41):
        q=Q(j,40);d=co*co+(1-co*co)*q
        ck('hemisphere cap boundary comparison',q<=d<=1)
# Exact parallelogram defect of reversible Finsler infinitesimal deformation.
for n in range(2,9):
    e=tuple([Q(1)]+[Q(0)]*(n-1));f=tuple([Q(0),Q(1)]+[Q(0)]*(n-2))
    q=lambda p:-2*p[0]**4/dot(p,p)
    ck('Finsler nonquadratic derivative',q(add(e,f))+q(add(e,sc(-1,f)))-2*q(e)-2*q(f)==2)
    for rep in range(30):
        p=tuple(Q(rng.randrange(-3,4)) for i in range(n))
        if dot(p,p)==0:continue
        ck('odd homogeneous generator',sc(-1,p)[0]**3/dot(p,p)==-p[0]**3/dot(p,p))
        ck('Finsler derivative even degree two',q(sc(-3,p))==9*q(p))
# Regular simplex geometry: centroid circumradius² = n/(2(n+1))*side².
for n in range(2,31):
    verts=[]
    for i in range(n+1):
        verts.append(tuple(Q(i==j)-Q(1,n+1) for j in range(n+1)))
    ck('regular simplex norm-one projection obstruction',dot(verts[0],verts[0])==Q(n,n+1)>Q(1,2))
    for a,b in itertools.combinations(verts,2):
        d=add(a,sc(-1,b));ck('regular simplex pairwise squared distance',dot(d,d)==2)
for k,v in sorted(C.items()):print(k,v)
print('Round XXXIV exact supporting assertions:',sum(C.values()))
print('PASS: finite calibrations and obstructions; ACR remains an open conjecture.')
