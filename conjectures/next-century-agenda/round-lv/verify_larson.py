from collections import Counter
from itertools import combinations

def run():
    R=("001100010101000000","010101000000110000","000000110000010101","111100000000000000","001111000000000000","000000111100000000","000000110011000000","000000000000111100","000000000000110011")
    c=tuple(sum(int(R[i][j])<<i for i in range(9))for j in range(18));E=(1<<18)-1
    checks=0
    def ck(x):
        nonlocal checks
        assert x
        checks+=1
    def mask(S):return sum(1<<i for i in S)
    def rank(m):
        piv=[0]*9
        for j,x0 in enumerate(c):
            if not(m>>j&1):continue
            x=x0
            while x:
                k=x.bit_length()-1
                if piv[k]:x^=piv[k]
                else:piv[k]=x;break
        return sum(bool(x) for x in piv)
    def split(m):return sum(((m>>(2*i))&3) in(1,2)for i in range(9))
    bases={mask(S)for S in combinations(range(18),9)if rank(mask(S))==9}
    V={m for m in bases if E^m in bases}
    ck(len(bases)==14848);ck(len(V)==5568)
    S={m:split(m)for m in V};ck(Counter(S.values())=={3:1728,7:3456,9:384})
    N1=((15,0,0),(0,18,3),(0,27,6));N2=((90,48,0),(24,139,21),(0,189,27));levels=(3,7,9)
    adj={};edge=[0,0]
    for m in V:
        ins=[i for i in range(18)if m>>i&1];outs=[i for i in range(18)if not m>>i&1]
        for j,N in ((1,N1),(2,N2)):
            ns={m^mask(X)^mask(Y)for X in combinations(ins,j)for Y in combinations(outs,j)}&V
            counts=tuple(sum(S[n]==z for n in ns)for z in levels);ck(counts==N[levels.index(S[m])]);edge[j-1]+=len(ns)
            if j==1:adj[m]=ns
    ck(edge==[2*55584,2*478656])
    left=set(V);comps=[]
    while left:
        m=next(iter(left));left.remove(m);q=[m]
        for a in q:
            for b in adj[a]:
                if b in left:left.remove(b);q.append(b)
        comps.append(set(q))
    c3=next(C for C in comps if len(C)==1728);c79=next(C for C in comps if len(C)==3840)
    ck(len(comps)==2 and c3=={m for m in V if S[m]==3} and c79==V-c3)
    ck(all(E^m in c3 for m in c3) and all(E^m in c79 for m in c79))
    X=mask(i-1 for i in [1,2,3,7,8,9,13,14,15]);Y=mask(i-1 for i in [1,2,3,5,7,9,11,13,15]);ck(X in c3 and Y in c79 and (X^Y).bit_count()==4)
    hist=Counter((a^b).bit_count()//2 for a in c3 for b in c79)
    ck(hist==dict(zip(range(2,8),[82944,829440,2405376,2405376,829440,82944])));ck(sum(hist.values())==6635520)
    return checks
if __name__=='__main__':print(run())
