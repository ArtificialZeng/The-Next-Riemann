from fractions import Fraction as Q
from itertools import product, combinations_with_replacement, combinations
from math import comb, prod

def verify():
    checks=0
    def ck(x):
        nonlocal checks
        assert x
        checks+=1
    def binom(a,b):
        return comb(a,b) if a>=b>=0 else 0
    for p,q in product(range(1,21),repeat=2):
        n=p+q
        index=nullity=0
        for k,l in product(range(7),repeat=2):
            E=Q(n*k*(k+p-1),p); F=Q(n*l*(l+q-1),q)
            mark=-q*E+p*F
            eig=E+F-2*n
            dim=(binom(p+k,p)-binom(p+k-2,p))*(binom(q+l,q)-binom(q+l-2,q))
            ck((eig<0)==((k,l) in [(0,0),(1,0),(0,1)]))
            ck((eig==0)==((k,l)==(1,1)))
            ck(E==(p*(eig+2*n)-mark)/n)
            ck(F==(q*(eig+2*n)+mark)/n)
            if eig<0:index+=dim
            if eig==0:nullity+=dim
        ck(index==n+3); ck(nullity==(p+1)*(q+1))
        ck(p*Q(q,p)+q*Q(p,q)==n)
        ck(Q(1)+Q(q,p)==Q(n,p)); ck(Q(1)+Q(p,q)==Q(n,q))
        for U,V in product(range(4),repeat=2):
            A=Q(n*U,p); B=Q(n*V,q)
            second=-(A+B); fourth=A*A+6*A*B+B*B
            ck(fourth-second*second==4*A*B)
            ck((fourth==second*second)==(U==0 or V==0))
    def pairings(seq):
        if not seq: yield []
        else:
            a,*rest=seq
            for i,b in enumerate(rest):
                for P in pairings(rest[:i]+rest[i+1:]):
                    yield [(a,b)]+P
    P=list(pairings(list(range(6))))
    ck(len(P)==15)
    ck(sum(all((a<3)!=(b<3) for a,b in p) for p in P)==6)
    ck(sum(sum((a<3)!=(b<3) for a,b in p)==1 for p in P)==9)
    for n in range(2,6):
        table={ijk:sum((a+1)*(i+2)**2 for a,i in enumerate(ijk))-7 for ijk in combinations_with_replacement(range(n),3)}
        alt={ijk:prod(i+1 for i in ijk)-3 for ijk in table}
        def T(i,j,k): return table[tuple(sorted((i,j,k)))]
        def S(i,j,k): return alt[tuple(sorted((i,j,k)))]
        lhs=0
        for pairs in P:
            for v in product(range(n),repeat=3):
                inds=[0]*6
                for (a,b),i in zip(pairs,v):inds[a]=inds[b]=i
                lhs+=T(*inds[:3])*S(*inds[3:])
        dot=sum(T(*ijk)*S(*ijk) for ijk in product(range(n),repeat=3))
        trdot=sum(sum(T(i,i,k) for i in range(n))*sum(S(i,i,k) for i in range(n)) for k in range(n))
        ck(lhs==6*dot+9*trdot)
        A=[[i+j+1 if i!=j else 2*i-n+1 for j in range(n)] for i in range(n)]
        ck(sum(A[i][i] for i in range(n))==0)
        basis=list(product(range(n+2),repeat=2))
        def wedge(a,b):return tuple(a[i]*b[j]-a[j]*b[i] for i,j in basis if i<j)
        x=[int(i==n) for i in range(n+2)]
        nu=[int(i==n+1) for i in range(n+2)]
        df=[]
        for i in range(n):
            e=[int(j==i) for j in range(n+2)]
            Ae=[A[j][i] for j in range(n)]+[0,0]
            df.append(tuple(a-b for a,b in zip(wedge(e,nu),wedge(x,Ae))))
        for i,j in product(range(n),repeat=2):
            ck(sum(a*b for a,b in zip(df[i],df[j]))==int(i==j)+sum(A[k][i]*A[k][j] for k in range(n)))
    for g in (1,3):
        for m in range(1,11):
            dim=g*m; norm=m*(g*g-g)
            ck(norm==(g-1)*dim); ck(norm*(norm-dim)==dim*dim*(g-1)*(g-2))
    for g in (2,4,6):
        r=g//2
        for m1,m2 in product(range(1,11),repeat=2):
            dim=r*(m1+m2); t2=Q(m1,m2)
            csc2=1+1/t2; sec2=1+t2
            norm=r*r*(m1*csc2+m2*sec2)-dim
            ck(norm==(g-1)*dim); ck(norm*(norm-dim)==dim*dim*(g-1)*(g-2))
    lam=(-1,0,1)
    def r(f):
        return sum(Q(f[a]-f[b],lam[a]-lam[b]) for a,b in ((0,1),(1,2),(2,0)))/3
    for f in product(range(-3,4),repeat=3):
        ck(r(f)==Q(f[2]-f[0],2))
        ck((r(f)==0)==(f[2]==f[0]))
    coeff=[r([int(i==j) for i in range(3)]) for j in range(3)]
    expect=((1,0,-1),(0,0,0),(-1,0,1))
    for i,j in product(range(3),repeat=2):
        ck(coeff[i]*coeff[j]/3==Q(expect[i][j],12))
    # Four-block oriented simplex kernel and exact positive separating coefficient.
    for x,y,z in combinations(range(1,31),3):
        f=lambda u,v:Q((v-u)*(u+v)**2,9*u*v)
        d=-f(x,y)+f(x,z)-f(y,z)
        ck(d==Q((y-x)*(z-x)*(z-y)*(x+y+z),9*x*y*z))
        ck(d>0)
    for g in range(3,9):
        edges=list(combinations(range(g),2)); tri=list(combinations(range(g),3))
        boundary={t:{(t[1],t[2]):1,(t[0],t[2]):-1,(t[0],t[1]):1} for t in tri}
        for a,b,c,d in combinations(range(g),4):
            faces=((b,c,d),(a,c,d),(a,b,d),(a,b,c))
            ck(all(sum((-1)**i*boundary[t].get(e,0) for i,t in enumerate(faces))==0 for e in edges))
    return checks
if __name__=='__main__':
    print(verify())
