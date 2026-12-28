from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F

def run():
    n=0
    def ck(z):
        nonlocal n
        assert z
        n+=1
    cl=(0,0,1,1,2,3);E=frozenset(range(6))
    bases=[frozenset(b) for b in combinations(range(6),2) if cl[b[0]]!=cl[b[1]]]
    B=set(bases)
    states=[(a,b,E-a-b) for a in bases for b in bases if not a&b and E-a-b in B]
    ck(len(states)==60)
    A=[[F(not(a&b) and E-a-b in B) for b in bases]for a in bases]
    deg=list(map(sum,A))
    ck(Counter(deg)=={F(6):4,F(4):9})
    K=[[v/d for v in row]for row,d in zip(A,deg)]
    for i,j in product(range(13),repeat=2):ck(deg[i]*K[i][j]==deg[j]*K[j][i])
    def mm(a,b):return [[sum(x*y for x,y in zip(row,col))for col in zip(*b)]for row in a]
    T=[[F(i==j) for j in range(13)]for i in range(13)]
    cs=[F(1)]
    for k in range(1,14):
        T=mm(K,T);c=-sum(T[i][i] for i in range(13))/k;cs.append(c)
        for i in range(13):T[i][i]+=c
    roots=[F(1)]+[F(-1,2)]*5+[F(0)]*2+[F(1,3)]*2+[F(1,6)]*2+[F(1,2)]
    coeff=[F(1)]
    for u in roots:
        tmp=[F(0)]*(len(coeff)+1)
        for j,v in enumerate(coeff):tmp[j]+=v;tmp[j+1]-=u*v
        coeff=tmp
    ck(coeff==cs)
    ck(all(x==0 for row in T for x in row))
    ck(max(max(1+2*x,1-x) for x in roots if x!=1)==2)
    fixed=frozenset((0,2))
    S=[s for s in states if s[2]==fixed]
    ck(len(S)==6)
    ck(Counter(sum(t[1]==s[1] for t in states) for s in S)=={4:5,6:1})
    for q in (1,2):
        vol=cut=0
        # Direct graph enumeration via each pair redivision list.
        for s in product(S,repeat=q):
            same=[list(t for t in states if t[i]==u[i]) for i in range(3) for u in s]
            nbr=set()
            for i in range(3):
                for t in product(*same[i*q:(i+1)*q]):
                    if t!=s:nbr.add(t)
            vol+=len(nbr)
            cut+=sum(any(tj[2]!=fixed for tj in t) for t in nbr)
            ck(sum(all(tj[2]==fixed for tj in t) for t in nbr)==6**q-1)
        ck(cut==2*(26**q-6**q));ck(vol==6**q*(6**q-1)+cut)
    for q in range(1,101):
        cut=2*(26**q-6**q);vol=6**q*(6**q-1)+cut
        ck(F(cut,vol)<=3*F(13,18)**q)
        ck(F(cut,6**q*(6**q-1)*(1-F(1,10)**q))<=4*F(13,18)**q)
        ck(4**q<=F(cut,6**q*(1-F(1,10)**q)))
    return n
if __name__=='__main__':print(run())
