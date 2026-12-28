from itertools import combinations, product
from fractions import Fraction as F
from math import comb

def run():
    checks=0
    def ck(z):
        nonlocal checks
        assert z
        checks+=1
    # Exact finite cyclic exclusion analogue: uniform legal unordered sets,
    # then uniformly random labels; symmetric contact/near-contact coating.
    for L in range(7,19):
        for n in range(2,min(5,L//2)+1):
            for gap in range(1,min(3,L//n)+1):
                configs=[]
                for C in combinations(range(L),n):
                    distances=[min(y-x,L-y+x) for x,y in combinations(C,2)]
                    if min(distances)<gap: continue
                    J=distances.count(gap)
                    B=F(1) if J else F(1,2) if gap+1 in distances else F(0)
                    configs.append((C,J,B))
                if not configs:continue
                size=len(configs)
                p=sum((b for _,_,b in configs),F(0))/size
                j0=sum(j for _,j,_ in configs)/F(size)
                coat=sum(b>0 for _,_,b in configs)/F(size)
                for a in (F(1,4),F(1),F(7),F(100)):
                    z=1+a*p
                    weights=[(1+a*b)/z for _,_,b in configs]
                    ck(sum(weights)==size)
                    ck(all(w>=1/z for w in weights))
                    ck(sum((w*j for w,(_,j,_) in zip(weights,configs)),F(0))/size==((1+a)/z)*j0)
                    tv=sum((abs(w-1) for w in weights),F(0))/(2*size)
                    ck(tv<=a*p/z)
                    ck(sum((w for w,(_,_,b) in zip(weights,configs) if b>0),F(0))/size <= (1+a)*coat/z)
                    pos=[F(0)]*L
                    for w,(C,_,_) in zip(weights,configs):
                        for x in C:pos[x]+=w
                    ck(all(x==F(n*size,L) for x in pos))
    # Continuous bounds in the rational subsequence N=m², ε=1/m;
    # volume of R^3 unit ball <= 4*(22/7)/3.
    V=F(88,21)
    for m in range(20,401):
        N=m*m;e=F(1,m)
        lower=1-(2*N-3)*V*e**3
        ck(lower>0)
        for a in (F(1),F(N),F(N**3)):
            d=F(1,N**3)/(1+a)**3
            ck(d<e)
            pc=F(comb(N,2))*V*((e+d)**3-e**3)/lower
            # use bounds eps² d factor and log(1+a)<=a
            ck(pc<=F(50)*N*d)
            ck(a*pc<=F(50,N**2))
            ck(a*(1+a)*pc<=F(50,N**2))
            ck((1+a)/(1+a*pc)>0)
    return checks
if __name__=='__main__':print(run())
