"""Finite checks for the single-pullback obstructions. Python 3.10+, standard library."""
from itertools import combinations,product
from math import isqrt
from collections import Counter

def eta(p):
    s={i*i%p for i in range(1,p)}
    return [0]+[1 if i in s else -1 for i in range(1,p)]

def mixed(p):
    assert p not in (2,3,431)
    rows=[[] for _ in range(p)]
    cols=[[] for _ in range(p)]
    chi=eta(p)
    for x,y in product(range(p),repeat=2):
        if (x*x+x*y+y**3+1)%p==0:
            rows[x].append(y)
            cols[y].append(x)
    n=Counter()
    for x,R in enumerate(rows):
        disc=(-4*x**3-27*(x*x+1)**2)%p
        if disc:
            n[len(R)]+=1
            assert chi[disc]==(-1 if len(R)==1 else 1)
            assert len(R) in (0,1,3)
    assert (2*n[1]-sum(n.values()))**2<=9*p
    assert all(len(C)==1+chi[(y*y-4*y**3-4)%p] for y,C in enumerate(cols))
    N=sum(map(len,rows))
    assert (N-p)**2<=4*p
    xused,yused=set(),set()
    tiles=[]
    for x,R in enumerate(rows):
        if len(R)!=3 or x in xused:continue
        for y,z in combinations(R,2):
            if y in yused or z in yused or len(cols[y])!=2:continue
            u,=set(cols[y])-{x}
            assert z not in rows[u]
            if u in xused:continue
            tiles.append((x,u,y,z))
            xused.update((x,u));yused.update((y,z))
            break
    assert 2*len(tiles)==len(xused)==len(yused)
    return N,n[3],len(tiles),tiles[:1]

def gram_max(rows, bound, p):
    # Bit masks for positive, negative and nonzero positions, exact dot products.
    def signs(v):
        return (sum(1<<i for i,x in enumerate(v) if x>0),
                sum(1<<i for i,x in enumerate(v) if x<0))
    v=list(map(signs,rows))
    top=0
    for (a,b),(c,d) in combinations(v,2):
        val=((a&c)|(b&d)).bit_count()-((a&d)|(b&c)).bit_count()
        top=max(top,abs(val))
    assert top*top<=bound**2*p
    return top

def cycles(p):
    tau=lambda x:pow(1-x,-1,p)
    chi=eta(p)
    keep=[x for x in range(2,p) if tau(x)!=x]
    orbits=[(x,tau(x),tau(tau(x))) for x in keep if x<min(tau(x),tau(tau(x)))]
    assert sorted(sum((list(t) for t in orbits),[]))==keep
    R=[];G=[]
    for i,j,k in orbits:
        assert tau(k)==i
        block=[[chi[(y-a)*(y-tau(a))%p] for y in range(p)] for a in (i,j,k)]
        for y,(a,b,c) in enumerate(zip(*block)):
            assert a*b*c==int(y not in (i,j,k))
        R.extend(block)
        G.append([chi[(i-y)*(j-y)*(k-y)%p] for y in range(p)])
    return len(G),gram_max(R,3,p),gram_max(G,5,p)

def image(p):
    # All scaling-stable sets in F_p are unions of the orbits {0}, F_p^*.
    a=Counter((x-y)*z%p for x,y,z in product(range(1,p),repeat=3) if x!=y)
    assert all(a[i]==(p-1)*(p-2) for i in range(1,p))
    return a[1]

if __name__=="__main__":
    for p in (7,13,31,61,127,251,509,1009):
        assert all(p%i for i in range(2,isqrt(p)+1))
        print('p',p,'mixed: zeros,three,packing,first',mixed(p),
              'orbits,max_pair,max_six',cycles(p))
    for p in (3,5,7,11,19,31,61):
        print('all-scalars image',p,'count per nonzero output',image(p))
