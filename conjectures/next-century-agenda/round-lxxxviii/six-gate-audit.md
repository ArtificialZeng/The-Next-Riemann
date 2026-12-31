<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->
# Round LXXXVIII · Six gates and deterministic census

1. **Survival: failed.** The five-point Hinge order has eight extensions. No fair two-level endpoint works even without the factor-two bound. Appending any chain preserves failure.
2. **Native formulation: pass.** A linear extension is a monotone bijection to Fin n. Joint events, cardinalities, positive gaps and all tilt coefficients are integers. The word catalogue is proved bijective with that subtype.
3. **Sharpness: pass for negative evidence.** At most four elements, for distinct pairs the segment condition equals exact balance. The 2+1 example attains and needs factor two. The five-element antichain gives strict ordinary CPC, 12<16; Hinge exposes equality. No small counterexample is inferred merely from a failed search.
4. **Projections: conditional only.** Both projections are proved independently of the negative theorem. The assumption that two fresh open problems were available failed the December source check.
5. **Anti-collapse: instance separation.** The ordinary properties both hold on Hinge. The obstruction is also distinct from Luke's width-two failure of the adjacent variant. The auxiliary prefix control is not a nominated repair.
6. **Kernel and reproduction:** see [verification.txt](verification.txt). External balance certificates and the Python census are not Lean inputs.

## Scope and interpretation

Generate unlabeled orders by adding a maximal element above each order ideal. Deleting a maximal element gives the reverse induction. Refinement colors use predecessor and successor profiles; minimize the relabeled order lexicographically within equal-color classes. Isomorphic orders have the same allowed canonical forms, and equality of forms exhibits an isomorphism. Lexicographic comparisons are deterministic. The nonempty counts are 1,2,5,16,63,318,2045. The empty order is a chain, covered by the general kernel proof.

For each order, count extensions by minimal-element recursion. The census vector is [extensions, positive gap squares checked, positive diagonal products, equalities among those, adjacent-1 violations, adjacent-2 violations]. Gaps beyond k+l=n−1 cannot contribute. Chain balance in the output uses a vacuous sentinel of 1. Across all 2,450 orders: **6,847,212** ordinary tests, **406,845** positive diagonal products and **136,178** tight ones. No ordinary violation. The two adjacent tests each fail 15,165 times.

For a pair with counts A,B, fairness forces multiplier ratio B:A. Retain the pair only if max(A,B)≤2 min(A,B). For each marked square evaluate the determinant difference on the segment uniform→(B,A). Its polynomial q₀+q₁t+q₂t² is nonnegative throughout [0,1] exactly when both ends pass and any interior minimum passes. The only additional test is q₂>0, 0<−q₁<2q₂, q₁²>4q₀q₂. This checks all rational rays, not just samples. Zero diagonal products stay zero. Equal-count pairs use the already tested uniform measure.

| n | Nonchains | No segment | No endpoint |
|---:|---:|---:|---:|
|2|1|0|0|
|3|4|0|0|
|4|15|0|0|
|5|62|8|8|
|6|317|74|74|
|7|2044|634|634|

The matching totals do not prove a universal endpoint-to-segment implication. The replay also runs 137 labeled construction records, not necessarily distinct, including disjoint and ordinal sums, duals, fences, trees, forests, crowns, standard examples, N, Boolean B3 and the CPP family. B1 and B2 occur in the census. The label “width2-tight” denotes a width-two control with a 2+2 block, not a claim of exact 1/3 balance; the padded 2+1 controls give exact tightness. All pair counts use ideal DP. Up to 15,000 extensions all triples are checked; above that, selected ordered triples only. Segment tests on these records are limited to nonchains with at most 500 extensions. None means not run. The five CPP23 parameter choices include n=15 in addition to the requested 8–14 range. Signed checks use actual re-marked rank differences and never enter the positive-gap census.

## replay.py · Python 3.11 or later, assertions enabled

```python
if not __debug__: raise RuntimeError("Enable assertions")
from itertools import permutations, product, combinations
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction

def closure(n,edges):
    p=[0]*n
    for a,b in edges:p[b]|=1<<a
    for a in range(n):
        for b in range(n):
            if p[b]>>a&1:p[b]|=p[a]
    assert all(not (p[i]>>i&1) for i in range(n))
    return tuple(p)

def edges(p):
    return [(a,b) for b,m in enumerate(p) for a in range(len(p)) if m>>a&1]

def canonical(p):
    n=len(p)
    # directed in/out degree invariants and neighbor-degree refinement
    succ=[sum(1<<j for j in range(n) if p[j]>>i&1) for i in range(n)]
    c=[(p[i].bit_count(),succ[i].bit_count()) for i in range(n)]
    while True:
        labels={v:k for k,v in enumerate(sorted(set(c)))}
        q=[labels[x] for x in c]
        nc=[(q[i],tuple(sorted(q[j] for j in range(n) if p[i]>>j&1)),tuple(sorted(q[j] for j in range(n) if succ[i]>>j&1))) for i in range(n)]
        if len(set(nc))==len(set(c)):break
        c=nc
    groups=[[i for i in range(n) if q[i]==j] for j in range(len(set(q)))]
    best=None
    for blocks in product(*(permutations(g) for g in groups)):
        order=sum(blocks,())
        a=tuple(sum(1<<i for i,x in enumerate(order) if p[y]>>x&1) for y in order)
        if best is None or a<best:best=a
    return best

def all_posets(P):
    n=len(P[0]);seen=set()
    for p in P:
        for d in range(1<<n):
            if all(p[i]&~d==0 for i in range(n) if d>>i&1):
                a=canonical(p+(d,))
                seen.add(a)
    return sorted(seen)

def extensions(p):
    n=len(p)
    def visit(mask,path):
        if mask==(1<<n)-1:
            yield tuple(path);return
        for i in range(n):
            if not(mask>>i&1 or p[i]&~mask):
                yield from visit(mask|1<<i,path+[i])
    yield from visit(0,[])

def enumerate_tables(p):
    n=len(p);N=n*n
    pairs=[0]*N
    tables=[[0]*N for _ in range(n**3)]
    rank_pairs=[[(i,j,i*n+j) for j in range(i+1,n)] for i in range(n)]
    rank_triples=[(i,j,k,(j-i)*n+k-j) for i in range(n) for j in range(i+1,n) for k in range(j+1,n)]
    total=0
    for a in extensions(p):
        total+=1
        for i,x in enumerate(a):
            for _,j,_ in rank_pairs[i]:
                pairs[x*n+a[j]]+=1
        for i,j,k,v in rank_triples:
            tables[(a[i]*n+a[j])*n+a[k]][v]+=1
    return total,pairs,tables

def check(p):
    n=len(p)
    total,pairs,tables=enumerate_tables(p)
    fractions=[min(pairs[x*n+y],pairs[y*n+x]) for x in range(n) for y in range(x) if not((p[x]>>y&1)or(p[y]>>x&1))]
    balance=max(fractions,default=total)
    assert 3*balance>=total
    cnt=nt=eq=0;bad1=bad2=0
    for x,y,z in permutations(range(n),3):
        f=tables[(x*n+y)*n+z]
        for k in range(1,n-1):
            for l in range(1,n-k):
                a=f[k*n+l]; b=f[(k+1)*n+l] if k+1<n else 0
                c=f[k*n+l+1] if l+1<n else 0
                d=f[(k+1)*n+l+1] if max(k+1,l+1)<n else 0
                # k+l+2 <= n-1 is only potentially nontrivial; larger gaps RHS zero
                cnt+=1
                assert b*c>=a*d, (p,x,y,z,k,l,a,b,c,d)
                if a*d:
                    nt+=1;eq+=int(b*c==a*d)
                if k+2<n and l+1<n:bad1+=int(f[(k+2)*n+l]*c>b*d)
                if k+1<n and l+2<n:bad2+=int(f[k*n+l+2]*b>c*d)
    return total,cnt,nt,eq,bad1,bad2,Fraction(balance,total), tables
def census():
    P=[(0,)]
    for n,c in enumerate([1,2,5,16,63,318,2045],1):
        if n>1:P=all_posets(P)
        assert len(P)==c
        sums=[0]*6;lowest=Fraction(1)
        for p in P:
            *nums,bal,_=check(p)
            sums=[a+b for a,b in zip(sums,nums)]
            lowest=min(lowest,bal)
        print('census',n,len(P),sums,'min balance',lowest,flush=True)


def ideal_counts(p):
    n=len(p);full=(1<<n)-1
    forward={0:1};avail={}
    for m in range(full+1):
        if m not in forward:continue
        a=[i for i in range(n) if not (m>>i&1 or p[i]&~m)]
        avail[m]=a
        for i in a:
            mm=m|1<<i;forward[mm]=forward.get(mm,0)+forward[m]
    backward={full:1}
    for m in sorted(forward,reverse=True):
        if m!=full:backward[m]=sum(backward[m|1<<i] for i in avail[m])
    assert forward[full]==backward[0]
    return forward,backward,avail

def dp_table(p,xyz,C):
    n=len(p);x,y,z=xyz;forward,backward,avail=C
    states=defaultdict(Counter);f=Counter()
    # states (x rank, y rank or -1), only while z absent
    for m in sorted(forward):
        # append x as first of marked triple
        if not m&((1<<x)|(1<<y)|(1<<z)):
            if x in avail[m]:states[m|1<<x][(m.bit_count(),-1)]+=forward[m]
        if m not in states:continue
        rank=m.bit_count()
        for i in avail[m]:
            mm=m|1<<i
            if i==z:
                for (a,b),c in states[m].items():
                    if b>=0:f[b-a,rank-b]+=c*backward[mm]
            elif i==y:
                for (a,b),c in states[m].items():
                    assert b<0
                    states[mm][a,rank]+=c
            else:
                states[mm].update(states[m])
        del states[m]
    return f

def targeted_check(name,p,marks=None):
    n=len(p);C=ideal_counts(p);F,B,A=C;total=B[0]
    balance=0;has=False
    for x in range(n):
        for y in range(x):
            if (p[x]>>y&1) or (p[y]>>x&1):continue
            has=True
            v=sum(F[m]*B[m|1<<x] for m in F if not m>>y&1 and x in A[m])
            balance=max(balance,min(v,total-v))
    assert not has or 3*balance>=total
    # dense extension enumeration checked against independent DP on selected triple
    if total<=15000:
        total2,c,nt,eq,b1,b2,bal,T=check(p)
        assert total2==total and (not has or bal==Fraction(balance,total))
        if n>=3:
            xyz=(0,n//2,n-1);f=dp_table(p,xyz,C)
            dense=T[(xyz[0]*n+xyz[1])*n+xyz[2]]
            assert all(dense[k*n+l]==f[k,l] for k in range(1,n-1) for l in range(1,n-k))
        scope='all triples'
    else:
        # representative targeted triples, not blanket all-triple claim
        marks=marks or [(0,n//2,n-1),(0,1,2),(n-3,n-2,n-1),(0,1,n-1),(0,n//2-1,n//2)]
        marks=sorted(set(x for m in marks for x in permutations(m)))
        c=nt=eq=b1=b2=0
        for xyz in marks:
            f=dp_table(p,xyz,C)
            for k in range(1,n-1):
                for l in range(1,n-k):
                    a,b,d,e=f[k,l],f[k+1,l],f[k,l+1],f[k+1,l+1]
                    assert b*d>=a*e,(name,xyz,k,l,a,b,d,e)
                    c+=1
                    if a*e:nt+=1;eq+=int(b*d==a*e)
                    b1+=int(f[k+2,l]*d>b*e)
                    b2+=int(f[k,l+2]*b>d*e)
        scope='selected '+str(len(marks))+' ordered triples'
    have=None
    if total<=500 and has:
        cf,cg,ce,cw=candidate(p);have=(len(cf),len(cg),len(ce))
    print('target',name,'n',n,'ext',total,'balance',Fraction(balance,total) if has else 'chain',scope,[c,nt,eq,b1,b2],'fair pairs',have,flush=True)

def chain_union(sizes):
    n=sum(sizes);a=0;E=[]
    for s in sizes:
        E += [(i,i+1) for i in range(a,a+s-1)];a+=s
    return closure(n,E)
def ordinal(p,q):
    n=len(p);m=len(q)
    return closure(n+m,edges(p)+[(a+n,b+n) for a,b in edges(q)]+list(product(range(n),range(n,n+m))))
def dual(p):return closure(len(p),[(b,a) for a,b in edges(p)])
def targeted():
    for n in range(8,15):
        tests=[]
        tests.append(('chain+point',chain_union((n-1,1))))
        tests.append(('2+chain',chain_union((n-2,2))))
        tests.append(('3+chain',chain_union((n-3,3))))
        tests.append(('2+2+chain',chain_union((n-4,2,2))))
        tests.append(('pendant',closure(n,[(i,i+1) for i in range(n-2)]+[(n//2,n-1)])))
        tests.append(('width2-tight',ordinal(chain_union((n-4,)),chain_union((2,2)))))
        tests.append(('2+2+chain-indep',chain_union((2,2,n-4))))
        tests.append(('2+1 ordinal',ordinal(chain_union((n-3,)),chain_union((2,1)))))
        tests.append(('3+1 ordinal',ordinal(chain_union((n-4,)),chain_union((3,1)))))
        tests.append(('fence',closure(n,[(i,i+1) if i%2==0 else (i+1,i) for i in range(n-1)])))
        tests.append(('tree',closure(n,[((i-1)//2,i) for i in range(1,n)])))
        tests.append(('forest',closure(n,[((i-2)//2,i) for i in range(2,n)])))
        tests.append(('N ordinal',ordinal(closure(4,[(0,2),(1,2),(1,3)]),chain_union((n-4,)))))
        if n%2==0:
            m=n//2
            tests.append(('crown',closure(n,[(i,m+i) for i in range(m)]+[(i,m+(i+1)%m) for i in range(m)])))
            tests.append(('standard',closure(n,[(i,m+j) for i in range(m) for j in range(m) if i!=j])))
        if n==8:tests.append(('Boolean B3',closure(8,[(i,j) for i in range(8) for j in range(8) if i!=j and i&j==i])))
        for name,p in tests:
            targeted_check(name,p)
            if name in ('pendant','N ordinal','crown','forest','width2-tight'):
                targeted_check(name+' dual',dual(p))
    # CPP23 Proposition 7.1 family, k>=2, ell>=3; mark endpoints included so no ambiguous empty-chain convention.
    for k,l in [(2,3),(3,4),(2,5),(4,5),(5,7)]:
        n=k+l+3
        # chain of k+l elements; z1=0,z2=k,z3=k+l-1, u,v,w remaining
        z=(0,k,k+l-1);u,v,w=range(k+l,k+l+3)
        p=closure(n,[(i,i+1) for i in range(k+l-1)]+[(k-1,u),(u,k+1),(k,v),(k,w)])
        f=dp_table(p,z,ideal_counts(p))
        nums=[f[k,l+2],f[k+1,l],f[k,l+1],f[k+1,l+1]]
        assert nums==[(l+1)*l,2*(l-1),2*l,l*(l-1)]
        assert nums[0]*nums[1]>nums[2]*nums[3]
        signed=Counter()
        for word in extensions(p):
            i,j,h=map(word.index,z)
            signed[i-j,h-i]+=1
        a,b=-k-1,k+l+1
        assert [signed[a,b],signed[a+1,b+1],signed[a+1,b],signed[a,b+1]]==[nums[1],nums[0],nums[2],nums[3]]
        # signed-gap conjugation F'(-a,a+b)=F(a,b) by swapping first two marks
        print('CPP23',k,l,nums,'CPC2 RHS vs LHS',nums[0]*nums[1],nums[2]*nums[3],flush=True)
        targeted_check('CPP23',p,[z])
    p=closure(5,[(0,1),(1,2),(3,1),(0,4),(4,2)])
    f=dp_table(p,(0,1,2),ideal_counts(p))
    v=[f[3,1],f[1,2],f[2,1],f[2,2]]
    assert v[0]*v[1]==2 and v[2]*v[3]==1
    signed=Counter((w.index(2)-w.index(0),w.index(1)-w.index(2)) for w in extensions(p))
    assert [signed[i,j] for i in (3,4) for j in (-2,-1)]==[1,1,1,2]
    print('CPP2026 corrected width2',v,'CPC1 violated; CPC check passes',flush=True)
    check(p)
    print('PASS')


def candidate(p):
    n=len(p);total,pairs,T=enumerate_tables(p);N=n*n
    triples=list(permutations(range(n),3))
    grids=[((x*n+y)*n+z,k*n+l,(k+1)*n+l,k*n+l+1,(k+1)*n+l+1) for x,y,z in triples for k in range(1,n-2) for l in range(1,n-k-2) if T[(x*n+y)*n+z][k*n+l]*T[(x*n+y)*n+z][(k+1)*n+l+1]]
    good=[];fails=[];endpoint=[];feasible=[]
    for x,y in combinations(range(n),2):
        A=pairs[x*n+y];B=pairs[y*n+x]
        if not (A<=2*B and B<=2*A):continue
        feasible.append((x,y,A,B))
        if A==B:good.append((x,y));endpoint.append((x,y));continue
        F=[[0]*N for _ in range(n**3)]
        R=[(i,j,k,(j-i)*n+k-j) for i in range(n) for j in range(i+1,n) for k in range(j+1,n)]
        for a in extensions(p):
            if a.index(x)<a.index(y):
                for i,j,k,v in R:F[(a[i]*n+a[j])*n+a[k]][v]+=1
        fail=None;epfail=False
        for idx,i,j,k,l in grids:
            a,b,c,d=(T[idx][h] for h in (i,j,k,l))
            aa,bb,cc,dd=(B*F[idx][h]+A*(T[idx][h]-F[idx][h]) for h in (i,j,k,l))
            # quadratic on interval: P(s)= (b+s(bb-b))(c+s(cc-c))-(a+s(aa-a))(d+s(dd-d))
            q0=b*c-a*d;q1=b*(cc-c)+c*(bb-b)-a*(dd-d)-d*(aa-a);q2=(bb-b)*(cc-c)-(aa-a)*(dd-d)
            ef=q0+q1+q2<0
            interior=q2>0 and 0< -q1<2*q2 and 4*q0*q2<q1*q1
            if ef:epfail=True
            if ef or interior:
                fail=((idx//N,(idx//n)%n,idx%n),divmod(i,n),(a,b,c,d),(aa,bb,cc,dd),(q0,q1,q2),'endpoint' if ef else 'interior')
                if ef:break
        if not epfail:endpoint.append((x,y))
        if fail is None:good.append((x,y))
        else:fails.append(((x,y,A,B),fail))
    return feasible,good,endpoint,fails
def run():
    P=[(0,)]
    for n in range(1,8):
        if n>1:P=all_posets(P)
        checked=0;bad=0;endpointbad=0;first=None;firstinterior=None
        for p in P:
            if len(edges(p))==n*(n-1)//2:continue
            f,g,e,w=candidate(p);assert f
            checked+=1
            bad+=not bool(g);endpointbad+=not bool(e)
            if not g and first is None:
                first=(p,edges(p),f,w);print('FIRST',n,first,flush=True)
            if not g and e and firstinterior is None:
                firstinterior=(p,edges(p),f,w);print('INTERIOR',n,firstinterior,flush=True)
        print('candidate',n,checked,bad,endpointbad,flush=True)


if __name__=='__main__':
    census();run()
    p=(0,0,2,3,7)
    assert check(p)[:7]==(8,360,6,3,1,1,Fraction(3,8))
    f,g,e,w=candidate(p)
    assert f==[(0,1,3,5),(3,4,5,3)] and not g and not e
    assert [v[1] for v in w]==[((0,3,4),(1,1),(1,1,1,1),(3,3,3,5),(0,-2,-4),'endpoint'),((1,0,3),(1,1),(1,1,1,1),(3,3,3,5),(0,-2,-4),'endpoint')]
    print('kernel witness',p,'LE',list(extensions(p)),'eligible pairs',f,'minors',w,flush=True)
    W=list(extensions(p))
    bonus=[t for t in W if t[:3]==(0,1,2)]
    assert len(bonus)==2 and sum(t.index(0)<t.index(1) for t in W+bonus)==5
    for x,y,z in permutations(range(5),3):
        def quad(words):
            H=Counter((t.index(y)-t.index(x),t.index(z)-t.index(y)) for t in words)
            return [H[i,j] for i,j in ((1,1),(2,1),(1,2),(2,2))]
        A,B,C,D=quad(W)
        a,b,c,d=quad(bonus)
        assert A*D<=B*C and a*d<=b*c and A*d+a*D<=B*c+b*C
    print('Hinge prefix control PASS')
    targeted()
```
