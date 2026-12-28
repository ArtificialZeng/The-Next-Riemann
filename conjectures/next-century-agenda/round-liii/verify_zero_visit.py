from itertools import combinations_with_replacement,combinations,product
from fractions import Fraction as F

def run():
    E=list(map(F,[-3,-1,0,2,5]))
    cuts=[E[0]-1]+[v for a,b in zip(E,E[1:]) for v in [(2*a+b)/3,(a+2*b)/3]]+[E[-1]+1,E[-1]+2]
    bars=[(a,b) for a in E for b in E if a<b]+[(a,None) for a in E]
    keys={}; checks=0
    for n in range(5):
        for B in combinations_with_replacement(bars,n):
            sig=tuple(sum(x<a and (y is None or y>b) for x,y in B) for a,b in combinations(cuts,2))
            assert sig not in keys; keys[sig]=B; checks+=1
            for x,y in bars:
                a1=max(t for t in cuts if t<x); a2=min(t for t in cuts if t>x)
                def rank(a,b): return sum(z<a and (w is None or w>b) for z,w in B)
                if y is None: r=rank(a2,cuts[-1])-rank(a1,cuts[-1])
                else:
                    b1=max(t for t in cuts if t<y); b2=min(t for t in cuts if t>y); assert a1<a2<b1<b2
                    r=rank(a2,b1)-rank(a1,b1)-rank(a2,b2)+rank(a1,b2)
                assert r==B.count((x,y)); checks+=1
            for k,s,m in product(range(1,4),[F(0),F(1,3),F(2)],[F(-1,7),F(0),F(5,9)]):
                u=-k*s*m; D=tuple((a+u,None if b is None else b+u) for a,b in B)
                assert tuple(None if b is None else b-a for a,b in B)==tuple(None if b is None else b-a for a,b in D); checks+=1
    assert (len(keys),checks)==(3876,166668)
    return checks
if __name__=='__main__': print(run())
