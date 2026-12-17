"""Exact, finite consistency tests. No fitted parameters or random search."""
from itertools import permutations, combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import sys
from collections import Counter

def vc(n,H):
    return max(i.bit_count() for i in range(1<<n)
               if len({i&h for h in H})==1<<i.bit_count())

def test(n,H,k,budget=50000):
    # A sample is (mask of revealed coordinates, mask of positive labels).
    ss=[(m,v) for m in range(1<<n) for v in sorted({m&h for h in H})]
    p=IDPool()
    def a(m,v,j):
        return p.id((m,v,j))
    with Solver(name="g4") as sol:
        for m,v in ss:
            for j in range(n):
                if m>>j&1:
                    sol.add_clause([a(m,v,j) if v>>j&1 else -a(m,v,j)])
            if m.bit_count()<=k:
                continue
            flags=[]
            for i in range(n):
                if not m>>i&1:
                    continue
                b=m^(1<<i)
                f=p.id(('edge',m,v,i))
                flags.append(f)
                for j in range(n):
                    if b>>j&1:
                        continue
                    x,y=a(m,v,j),a(b,b&v,j)
                    sol.add_clause([f,x,-y])
                    sol.add_clause([f,-x,y])
            sol.append_formula(CardEnc.atmost(flags,k,vpool=p,encoding=EncType.seqcounter).clauses)
        if budget:
            sol.conf_budget(budget)
        ok=sol.solve_limited() if budget else sol.solve()
        if ok is not True:
            return "UNSAT" if ok is False else "unknown"
        pos=set(x for x in sol.get_model() if x>0)
        A={(m,v):sum((1<<j) for j in range(n) if a(m,v,j) in pos) for m,v in ss}
        for (m,v),w in A.items():
            assert w&m==v
            edges=[(m^(1<<j),v&~(1<<j)) for j in range(n) if m>>j&1]
            assert sum(A[e]!=w for e in edges)<=k
        return "checked"

def small(n):
    vertices=range(1<<n)
    actions=[]
    for perm in permutations(range(n)):
        q=[sum((v>>i&1)<<j for j,i in enumerate(perm)) for v in vertices]
        actions.extend([[1<<(x^b) for x in q] for b in vertices])
    unseen=set(range(1,1<<(1<<n)))
    reps=Counter()
    counts=Counter()
    while unseen:
        m=min(unseen)
        H=[h for h in vertices if m>>h&1]
        orbit={sum(t[h] for h in H) for t in actions}
        unseen.difference_update(orbit)
        d=vc(n,H)
        result=test(n,H,d,0)
        reps[d,result]+=1
        counts[d,result]+=len(orbit)
        if result!="checked":
            print("exception",n,H,d,result,flush=True)
    print(n,"representatives",dict(reps),"all",dict(counts),flush=True)

def special():
    for n in (5,6,7,8):
        for name,H in [('even',[i for i in range(1<<n) if i.bit_count()%2==0]),
                       ('unit',[1<<i for i in range(n)]),
                       ('interval',[0]+[(1<<j)-(1<<i) for j in range(1,n+1) for i in range(j)])]:
            d=vc(n,H)
            print(name,n,len(H),d,test(n,H,d),flush=True)
    F=[sum(1<<((x+b)%7) for x in (0,1,3)) for b in range(7)]
    G=[sum(1<<i for i in range(9) if (i//3-a*(i%3)-b)%3==0) for a in range(3) for b in range(3)]
    G.extend(sum(1<<i for i in range(9) if i%3==b) for b in range(3))
    for name,n,H in [('Fano',7,F),('Fano+complements',7,F+[127^x for x in F]),('affine3',9,G)]:
        d=vc(n,H)
        print(name,n,len(H),d,test(n,H,d),flush=True)

def families():
    # Projection of the closed-neighborhood matrix in section 3.3 of
    # arXiv:2612.23478, first level, onto the F_2 points and lines.
    inc=[(s*2+t,4+a*2+b) for s in (0,1) for t in (0,1)
         for a in (0,1) for b in (0,1) if t==(a*s+b)%2]
    N=[sum(1<<j for j in range(8) if i==j or (min(i,j),max(i,j)) in inc)
       for i in range(8)]
    H=N+[0]+[1<<i for i in range(8)]
    assert len(set(H))==17
    for n,F in [(8,N),(8,H),(8,[x+(y<<4) for x in (1,2,4,8) for y in (1,2,4,8)]),
                (8,[x+(y<<4) for x in (0,1,3,7,15) for y in (0,1,3,7,15)])]:
        d=vc(n,F)
        print("extra",n,len(F),d,test(n,F,d),flush=True)

def cycle():
    # Coordinate 5 is the spare bit q, 0..4 are the vertices of C5.
    full=31
    def g(u):
        return any(u==sum(1<<((i+j)%5) for j in range(t))
                   for i in range(5) for t in (2,3))
    A={(m,v):v if m&32 else 32*int(g(full^m)) for m in range(64) for v in {m&0,m&32}}
    assert all(w&m==v for (m,v),w in A.items())
    k=max(sum(A[m^(1<<i),v&~(1<<i)]!=w for i in range(6) if m>>i&1)
          for (m,v),w in A.items())
    c=min(h.bit_count() for h in range(32) if all(A[m,0]==0 for m in range(32) if m&h==h))
    assert (k,c)==(2,3)
    print("C5 fixed map, sensitivity, certificate at five zeros:",k,c)

if __name__=='__main__':
    if 'small' in sys.argv:
        for n in range(1,5):
            small(n)
    if 'special' in sys.argv:
        special()
    if 'extra' in sys.argv:
        families()
        cycle()
