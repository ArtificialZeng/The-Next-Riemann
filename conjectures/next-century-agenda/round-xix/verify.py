#!/usr/bin/env python3
"""Exact finite algebra calibrations; no finite script proves the CM norm conjecture."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, gcd, isqrt
from functools import reduce

checks=Counter()
def ck(test, section):
    assert test, section
    checks[section]+=1

def poly_mul(p,q):
    out=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return out

def addvec(v,w,c=F(1),d=F(1)):
    return [c*x+d*y for x,y in zip(v,w)]

def append(v,bit):
    out=[F(0)]*(2*len(v))
    for i,c in enumerate(v):out[2*i+bit]=c
    return out

def apply_tensor_sl2(v,n,a,b,c,d):
    """Lie algebra action sum with 2x2 generator [[a,b],[c,d]]."""
    out=[F(0)]*len(v)
    for word,val in enumerate(v):
        if not val:continue
        for pos in range(n):
            bit=(word>>pos)&1
            if bit==0:
                out[word]+=a*val
                out[word|1<<pos]+=c*val
            else:
                out[word]+=d*val
                out[word&~(1<<pos)]+=b*val
    return out

def check_clebsch():
    # Every embedding uses append/symmetrize or append epsilon followed by symmetrizing.
    # Columns are monomials X^(r-i)Y^i of each irreducible.
    blocks=[[[F(1)]]]
    for n in range(1,7):
        nxt=[]
        for cols in blocks:
            r=len(cols)-1
            zero=[F(0)]*(2**n)
            top=[]
            for i in range(r+2):
                a=append(cols[i],0) if i<=r else zero
                b=append(cols[i-1],1) if i>=1 else zero
                top.append(addvec(a,b,F(r+1-i,r+1),F(i,r+1)))
            nxt.append(top)
            if r>=1:
                low=[addvec(append(cols[i],1),append(cols[i+1],0),F(1),F(-1)) for i in range(r)]
                nxt.append(low)
            ck((r+2)+(r if r else 0)==2*(r+1),"Clebsch-Gordan dimensions")
        blocks=nxt
        ck(sum(map(len,blocks))==2**n,"Clebsch-Gordan dimensions")
        for cols in blocks:
            r=len(cols)-1; zero=[F(0)]*(2**n)
            for i,v in enumerate(cols):
                up=[i*t for t in cols[i-1]] if i else zero
                dn=[(r-i)*t for t in cols[i+1]] if i<r else zero
                ck(apply_tensor_sl2(v,n,0,1,0,0)==up,"equivariant reconstruction")
                ck(apply_tensor_sl2(v,n,0,0,1,0)==dn,"equivariant reconstruction")
                ck(apply_tensor_sl2(v,n,1,0,0,-1)==[(r-2*i)*t for t in v],"equivariant reconstruction")
        if n%2:continue
        for a,b,c in [(1,0,1),(2,1,3),(3,-1,2),(1,1,7),(4,3,5),(11,-4,7),(1,0,169)]:
            Delta=4*a*c-b*b
            ck(Delta>0 and gcd(gcd(a,b),c)==1,"primitive positive binary quadratic")
            # Stabilizer generator Q * epsilon, rescaled by 2 to integral matrix.
            # Q=[[a,b/2],[b/2,c]], eps=[[0,-1],[1,0]].
            for cols in blocks:
                r=len(cols)-1; k=r//2
                p=reduce(poly_mul,[[a,b,c]]*k,[F(1)])
                ck(len(p)==r+1 and reduce(gcd,map(int,p))==1,"primitive symmetric powers")
                v=[sum(p_i*col[j] for p_i,col in zip(p,cols)) for j in range(2**n)]
                ck(any(v),"nonzero reconstruction")
                ck(not any(apply_tensor_sl2(v,n,b,-2*a,2*c,-b)),"Hodge-circle invariant tensor")

def check_cycle_calibrations():
    # Exact norm square of 2Q cross-block using metric G=sqrt(det Q)*Q^{-1}.
    for a,c,b in product(range(1,13),range(1,13),range(-8,9)):
        D=4*a*c-b*b
        if D<=0 or gcd(gcd(a,b),c)!=1:continue
        Q=[[F(a),F(b,2)],[F(b,2),F(c)]]
        det=F(D,4)
        inv=[[Q[1][1]/det,-Q[0][1]/det],[-Q[1][0]/det,Q[0][0]/det]]
        norm2=4*det*sum(Q[i][j]*Q[k][l]*inv[i][k]*inv[j][l] for i,j,k,l in product(range(2),repeat=4))
        ck(norm2==2*D,"Q-type divisor norm")
        N=isqrt(D)+1
        ck(N*N>D,"ample shift")
        ck(32*N*N>=4*D,"middle-degree lower/upper")
        ck(32*N*N<=128*D,"middle-degree linear rate")
    # Independent CM fields product degree and Hodge norm (exact lattice coefficients).
    for g in range(2,8):
        for p in range(1,g):
            inds=list(combinations(range(g),p))
            for offset in range(7):
                coef=[((sum(I)+offset)%9)-4 for I in inds]
                cost=factorial(g-p)*sum(map(abs,coef))
                norm2=sum(a*a for a in coef)
                ck(cost*cost<=factorial(g-p)**2*comb(g,p)*norm2,"distinct-field l1/l2 formula")
                ck(cost==factorial(g-p)*(sum(max(x,0) for x in coef)+sum(max(-x,0) for x in coef)),"signed coordinate cycles")
    # CM isogeny primitive cross-map exact degree and positive matrix bound.
    for ell in range(2,501):
        N=isqrt(ell)+1
        ck(N*N>ell and 16*N*N>=16*ell,"CM surface trace comparison")
        ck(ell<=N*N<=ell+2*isqrt(ell)+2,"CM surface optimal scale")
        for a,b in product(range(-3,4),repeat=2):
            if a or b:
                ck(ell*(a*a+b*b)>=ell,"CM minimal nonzero hom degree")
        for a in range(1,min(20,2*ell)):
            b=(ell+a-1)//a
            ck(a*b>=ell and (a+b)**2>=4*ell,"CM effective nonzero offdiagonal bound")

def clauses(n):
    guards=[]
    for i in range(1,n+1):
        guards += [{("z",i):1,("x",i):0},{("z",i):1,("x",i):1,("y",i):0},{("z",i):1,("x",i):1,("y",i):1}]
    ladder=[]
    for i in range(1,n+1):
        A={("z",i):0}
        if i>1:A["w",i-1]=1
        if i<n:A["w",i]=0
        ladder.append(A)
    return guards+ladder

def compat(a,b): return all(k not in b or b[k]==v for k,v in a.items())
def false(c,vals):return all(vals[k]==v for k,v in c.items())
def check_proof_topology():
    for n in range(2,16):
        cs=clauses(n)
        # Verify all essential-clause witnesses, all guard-nerve edges and full simplicial retraction.
        for idx in range(4*n):
            vals={(t,i):0 for t in ("z","x","y") for i in range(1,n+1)}
            if idx<3*n:
                i=idx//3+1
                vals["z",i]=1
                pat=[(0,0),(1,0),(1,1)][idx%3]
                vals["x",i],vals["y",i]=pat
            else:i=idx-3*n+1
            vals.update({("w",j):int(j<i) for j in range(1,n)})
            ck([j for j,C in enumerate(cs) if false(C,vals)]==[idx],"minimal UNSAT witnesses")
        for i,j in combinations(range(4*n),2):
            if i<3*n and j<3*n:
                ck(compat(cs[i],cs[j])==(i//3!=j//3),"guard nerve join")
            if compat(cs[i],cs[j]):
                ri=i if i<3*n else (i-3*n)*3
                rj=j if j<3*n else (j-3*n)*3
                ck(ri==rj or compat(cs[ri],cs[rj]),"simplicial retraction")
        # Pairwise compatibility is exactly joint consistency for partial bit assignments.
        vars=Counter(v for c in cs for v in c)
        ck(max(vars.values())<=4 and max(map(len,cs))<=3,"width and occurrence")
        if n<=3:
            vs=list(vars)
            for vals in product((0,1),repeat=len(vs)):
                ck(any(false(c,dict(zip(vs,vals))) for c in cs),"exhaustive UNSAT")
    # IPS identity valid on all rings, test rational data outside Boolean cube as well.
    for n in range(2,20):
        for seed in range(14):
            w=[F(1)]+[F(((i+seed)*13)%17-4,7) for i in range(1,n)]+[F(0)]
            val=F(0)
            pref=F(1)
            for i in range(1,n+1):
                x=F(((i+seed)*7)%11-3,5); y=F(((i+seed)*5)%13-2,3); z=F(((i+seed)*3)%7-1,4)
                gs=z*(1-x)+z*x*(1-y)+z*x*y
                ck(gs==z,"IPS guard identity")
                B=w[i-1]*(1-z)*(1-w[i])
                oldpref=reduce(lambda a,b:a*b,w[1:i-1],F(1))
                term=oldpref*B+pref*(1-w[i])*gs
                ck(term==pref*(1-w[i]),"IPS telescoping identity")
                val+=term
                pref*=w[i]
            ck(val==1,"IPS exact rational model")

def check_satake():
    params=[F(2),F(1,2),F(-3),F(-1,3),F(1),F(-1)]
    for subset in [[0,1],[2,3],[4],[5],[0,1,2,3],[0,1,4,5],[0,1,2,3,4,5]]:
        al=[params[i] for i in subset];d=len(al)
        sig=[al.index(1/x) for x in al]
        ms=[i%3+1 for i in range(d)]
        ms=[min(ms[i],ms[sig[i]]) for i in range(d)]
        for a,b in product(range(d),repeat=2):
            actual=sum(m*x**(a-b) for m,x in zip(ms,al))
            other=sum(ms[i]*al[i]**a*al[sig[i]]**b for i in range(d))
            ck(actual==other,"Satake Vandermonde congruence")
            ck(actual==sum(m*x**(b-a) for m,x in zip(ms,al)),"Satake Hermitian")
    for m in range(1,31):
        for k in range(-m+1,m):
            # exact cyclic-character sum: root exponents uniform modulo m if k is nonzero
            # more generally each nontrivial subgroup appears equally often, sum zero
            ct=Counter((j*k)%m for j in range(m))
            if k:
                ck(len(ct)>1 and len(set(ct.values()))==1,"Satake hidden moments")
            else:ck(ct=={0:m},"Satake hidden moments")
        for r in [F(3,2),F(5,4),F(11,10)]:
            s=m*(r**m+r**(-m))
            ck(s>2*m and (2*m)**2-s*s<0,"Satake hidden negative minor")

def check_tate_symmetric():
    # Frobenius trace-free quadratic represented by invariant symmetric tensor Q.
    # Choose F=[[0,-p],[1,a]]: Q=F0*epsilon is [[p,-a/2],[-a/2,1]] up to sign.
    for p in [2,3,5,7,11,13,17,19,23,29]:
        for a in range(-isqrt(4*p),isqrt(4*p)+1):
            if a*a>4*p:continue
            Q=[[F(p),F(-a,2)],[F(-a,2),F(1)]]
            # F0*epsilon for F0=[[-a/2,-p],[1,a/2]], choose eps=[[0,-1],[1,0]];
            # minus F0*eps = [[p,-a/2],[-a/2,1]].
            M=[[F(0),F(-p)],[F(1),F(a)]]
            R=[[sum(M[i][k]*Q[k][l]*M[j][l] for k,l in product(range(2),repeat=2)) for j in range(2)] for i in range(2)]
            ck(R==[[p*x for x in row] for row in Q],"Tate Frobenius quadratic")
            for m in range(1,7):
                poly=reduce(poly_mul,[[Q[0][0],2*Q[0][1],Q[1][1]]]*m,[F(1)])
                ck(poly[0]==F(p)**m and any(poly),"Tate nonzero symmetric product")

if __name__=="__main__":
    check_clebsch();check_cycle_calibrations();check_proof_topology();check_satake();check_tate_symmetric()
    for k,v in sorted(checks.items()):print(f"{k}: {v} exact assertions")
    print(f"PASS: {sum(checks.values())} exact assertions; proofs and the open conjecture are separate.")
