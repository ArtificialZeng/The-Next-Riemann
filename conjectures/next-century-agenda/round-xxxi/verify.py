#!/usr/bin/env python3
"""Round XXXI: exact supporting calculations. No check certifies CFDA."""
import itertools, json, math, random, xml.etree.ElementTree as ET
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import geometry_orbits as geo
from decoding_verify import run as decode_run

root=Path(__file__).parent
checks=0
def check(c):
    global checks
    assert bool(c)
    checks+=1

# Reproduce actual arbitrary-residue dihedral orbit scans; compare entire JSON.
data=geo.run()
check(json.loads(json.dumps(data))==json.loads((root/'geometry_orbits.json').read_text()))
checks+=data['checks']
for row in data['scans']:
    hist=row['kernel_dimension_histogram']
    if row['q']>64:check(hist=={0:row['regular_orbits']})
print("dihedral orbit exact supporting checks/evaluations",data['checks'],flush=True)

# Raw ANF ranks, actual Boolean Macaulay elimination, finite genuine truncated core d=20
checks+=decode_run()

# Exact monomial inequalities; distinguish ordered product counts from actual algebraic ranks.
for d in range(3,121):
    for m in range(1,d//3+1):
        if d%m:continue
        n=d//m
        check(math.comb(d,m)>=n**m)
        check(sum(math.comb(d,j) for j in range(m+1))>=n**m)
        check(3*(n//2)*n**(m-1)>=n**m)
        for D in range(m,min(d//2,m+4)):
            rows=2*(1<<m)*sum(math.comb(d,j) for j in range(D-m+1))
            cols=sum(math.comb(d,j) for j in range(D+1))
            x=F(D,d-D+1)
            check(F(rows,cols)<=2*(2*x)**m/(1-x))
print("monomial and rectangular-matrix bounds checked",flush=True)

def fwht(a):
    a=list(a);h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):u,v=a[j],a[j+h];a[j],a[j+h]=u+v,u-v
        h*=2
    return a
def ev(E,encoded,x):
    z=0
    for j in reversed(range(encoded.bit_length())):z=E.mul(z,x)^((encoded>>j)&1)
    return z
def counts(K,poles,c):
    out=[0]*(1<<len(poles));S=set(poles)
    for x in range(K.q+1):
        if x in S:continue
        y=0
        for i,(a,r) in enumerate(zip(poles,c)):
            z=0 if x==K.q else K.mul(r,x if a==K.q else K.inv[x^a])
            y|=K.tr[z]<<i
        out[y]+=1
    return out

# Direct quadratic subfield period and shift reconstruction with Walsh support.
for m in (6,8):
    H=geo.GF(m);q=H.q
    b0=7;r0=1
    s0=next(c for c in range(q) if H.tr[c])
    c0=H.mul(H.pow(b0,2),s0)
    y=[(-1)**H.tr[H.mul(H.mul(r0,b0),H.inv[H.pow(a,2)^H.mul(b0,a)^c0])] for a in range(q)]
    W=fwht(y)
    per=[b for b in range(q) if all(not W[u] or (u&b).bit_count()%2==0 for u in range(q))]
    check(per==[0,b0])
    # data indexed by trace-zero t; two-to-one map and matched values.
    vals={}
    for a in range(q):
        t=H.pow(H.mul(a,H.inv[b0]),2)^H.mul(a,H.inv[b0])
        if t in vals:check(vals[t]==y[a])
        vals[t]=y[a]
    template={t:(-1)**H.tr[H.mul(r0,H.mul(H.inv[b0],H.inv[t^s0]))] for t in vals}
    matches=[z for z in vals if all(v==template[t^z] for t,v in vals.items())]
    check(matches==[0])
    check(c0==H.mul(H.pow(b0,2),s0^matches[0]))
print("direct quadratic period/translation decoder verified",flush=True)

# Actual identical fixed-field joint distribution vs different higher Frobenius powers.
K=geo.GF(4);E=geo.GF(8);rootE=78
check(K.mod==19 and E.mod==285 and ev(E,K.mod,rootE)==0)
emb=[ev(E,z,rootE) for z in range(K.q)];check(len(set(emb))==K.q)
for a,b in itertools.product(range(K.q),repeat=2):
    check(emb[a^b]==emb[a]^emb[b]);check(emb[K.mul(a,b)]==E.mul(emb[a],emb[b]))
A=[0,1,2];C=[(1,1,12),(3,9,12)]
base=[counts(K,A,c) for c in C]
ext=[counts(E,[emb[a] for a in A],[emb[z] for z in c]) for c in C]
check(base[0]==base[1]==[2,2,1,1,1,2,3,2])
check(ext==[[36,28,34,28,34,28,22,44],[46,22,24,34,22,36,34,36]])
p=[]
for b,e in zip(base,ext):
    t1=-fwht(b)[-1];t2=-fwht(e)[-1];p.append([1,-t1,(t1*t1-t2)//2,-K.q*t1,K.q**2])
check(p==[[1,2,-11,32,256],[1,2,25,32,256]])
print("same-source different Frobenius tower verified",p,flush=True)

# Exact PGL2 mark and ideal collision conventions for all projectivities on F4.
F4=geo.GF(2);q=F4.q;inf=q
def apply_g(g,x):
    A,B,C,D=g
    if x==inf:
        return inf if C==0 else F4.mul(A,F4.inv[C])
    n=F4.mul(A,x)^B;den=F4.mul(C,x)^D
    return inf if den==0 else F4.mul(n,F4.inv[den])
G={}
for a,b,c,d in itertools.product(range(q),repeat=4):
    det=F4.mul(a,d)^F4.mul(b,c)
    if det==0:continue
    g=(a,b,c,d);p=tuple(apply_g(g,x) for x in range(q+1));G[p]=g
check(len(G)==q*(q*q-1))
for p,g in G.items():
    a,b,c,d=g;det=F4.mul(a,d)^F4.mul(b,c)
    pole=p.index(0)
    if a:
        ap=F4.mul(b,F4.inv[a]);e=F4.mul(c,F4.inv[a]);res=F4.mul(det,F4.inv[F4.pow(a,2)])
        check(ap==pole)
    else:
        ap=inf;e=F4.mul(d,F4.inv[b]);res=F4.mul(c,F4.inv[b]);check(ap==pole)
    check(res!=0)
    for x in range(q+1):
        if x==pole:continue
        z=p[x];left=0 if z==inf else F4.inv[z]
        if ap==inf:right=F4.mul(res,x)^e
        else:right=e if x==inf else F4.mul(res,F4.inv[x^ap])^e
        check(left==right)
for a,b in itertools.combinations(G,2):check(sum(x==y for x,y in zip(a,b))<=2)

# Exact Cauchy independence moment calculation over small fields, allowing zero residues.
for d,h in ((3,2),(3,4),(4,4)):
    K=geo.GF(d);q=K.q;A=list(range(h));U=list(range(h,q));Q0=len(U)
    vectors=[[sum(K.tr[K.mul(c,K.inv[x^a])]<<i for i,x in enumerate(U)) for c in range(q)] for a in A]
    hist=Counter()
    for c in itertools.product(range(q),repeat=h):
        z=0
        for a,b in zip(A,c):z^=vectors[a][b]
        hist[Q0-2*z.bit_count()]+=1
    for r in range(1,h//2+1):
        actual=F(sum(t**(2*r)*n for t,n in hist.items()),q**h)
        iid=F(sum(math.comb(Q0,j)*(Q0-2*j)**(2*r) for j in range(Q0+1)),2**Q0)
        check(actual==iid)
        check(actual>=math.prod(range(1,2*r,2))*math.prod(Q0-j for j in range(r)))
# actual large parity mean examples, no extrapolation of numerical searches
rng=random.Random(3107)
for d in (6,8,10):
    K=geo.GF(d);A=list(range(6));best=0
    for _ in range(1024):
        c=[rng.randrange(1,K.q) for _ in A]
        cnt=counts(K,A,c);v=abs(fwht(cnt)[-1]);best=max(best,v)
    Q=K.q+1-len(A)
    check(best*best*K.q>4*Q*Q)
    print("actual floor test q",K.q,"max selected full parity sum",best)
# Exact deletion wall for every possible puncture count in small fields.
for d in range(2,7):
    K=geo.GF(d);q=K.q
    ones=[x for x in range(q) if K.tr[x]];zeros=[x for x in range(q) if not K.tr[x]]
    for N in range(1,q+1):
        removed=set((ones+zeros)[:N-1]);Q=q+1-N
        p=F(sum(x not in removed for x in zeros),Q)
        gap=abs(p-F(1,2))
        check(gap==(F(N-1,2*Q) if N-1<=q//2 else F(1,2)))
print("actual error-floor and deletion-wall tests complete",flush=True)

# Odd-characteristic Artin–Schreier and tame Kummer checks.
def add(x,y,p):return (x%p+y%p)%p+p*((x//p+y//p)%p)
def mul(x,y,p,ns):
    a,b=x%p,x//p;c,d=y%p,y//p
    return (a*c+ns*b*d)%p+p*((a*d+b*c)%p)
def power(x,n,p,ns):
    z=1
    while n:
        if n&1:z=mul(z,x,p,ns)
        x=mul(x,x,p,ns);n>>=1
    return z
def trace(x,p,ns):return add(x,power(x,p,p,ns),p)
for p,ns in [(3,2),(5,2),(7,3)]:
    q=p*p
    for x in range(p,q):
        z=0;P=1
        for a in range(p):
            den=add(x,(-a)%p,p)
            z=add(z,power(den,q-2,p,ns),p);P=mul(P,den,p,ns)
        check(trace(z,p,ns)==0)
        check(power(P,(q-1)//2,p,ns)==((-1)**((p+1)//2))%p)
# validate that the SVG is a genuine vector artifact with its core annotation.
svg=ET.parse(root/'phase-diagram.svg')
check(svg.getroot().tag.endswith('svg'))
check("CFDA" in (root/'phase-diagram.svg').read_text())
print("Round XXXI exact supporting checks/evaluations:",checks,flush=True)
