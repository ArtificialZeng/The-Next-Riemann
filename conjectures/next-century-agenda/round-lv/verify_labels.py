from itertools import combinations, product, permutations
from collections import Counter,defaultdict
from math import factorial,prod

def run():
    n=0
    def ck(x):
        nonlocal n
        assert x
        n+=1
    # Uniform original matroids rank 2,3 with repeated parallel labels.
    for r,k,u in [(2,3,(2,2,1,1)),(2,3,(3,1,1,1)),(2,4,(3,2,2,1)),(3,3,(3,2,2,1,1))]:
        types=tuple(i for i,v in enumerate(u) for _ in range(v));E=frozenset(range(r*k))
        bases=[frozenset(b) for b in combinations(E,r) if len({types[i] for i in b})==r]
        bs=set(bases)
        def rec(rem):
            if not rem:yield ();return
            for b in bases:
                if b<=rem:
                    for s in rec(rem-b):yield (b,)+s
        states=list(rec(E))
        orig=lambda s:tuple(frozenset(types[i] for i in b) for b in s)
        c=Counter(map(orig,states))
        ck(set(c.values())=={prod(factorial(v) for v in u)})
        for s in states:
            o=orig(s)
            for i,j in combinations(range(k),2):
                U=s[i]|s[j]
                targets=Counter()
                for B in bases:
                    if B<=U and U-B in bs:
                        t=list(s);t[i]=B;t[j]=U-B
                        targets[orig(t)]+=1
                ck(set(targets.values())=={2**len(o[i]&o[j])})
    return n
if __name__=='__main__':print(run())
