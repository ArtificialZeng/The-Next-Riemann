from itertools import product
from fractions import Fraction as F

def run():
    nchecks=0
    def check(z):
        nonlocal nchecks
        assert z
        nchecks+=1
    for m in range(2,65):
        A=list(range(m));B=list(range(m-1))+[0]
        for i in range(m):
            for j in range(i+1,m+1):
                a,b=A[i:j],B[i:j]
                if i==0 and j==m:
                    check(m-len(set(a))==0 and m-len(set(b))==1)
                else:
                    check(len(set(a))==len(set(b))==j-i)
                    perm=dict(zip(a,b))
                    left=[x for x in range(m) if x not in perm]
                    right=[x for x in range(m) if x not in perm.values()]
                    perm.update(zip(left,right))
                    check(len(perm)==len(set(perm.values()))==m)
                    check(all(perm[x]==y for x,y in zip(a,b)))
    for m in range(1,8):
        for k in range(1,5):
            for rs in product(range(m+1),repeat=k):
                lo=max(0,sum(rs)-(k-1)*m);hi=min(rs)
                for t in range(lo,hi+1):
                    u=m-t; cursor=0; sets=[]
                    for r in rs:
                        c=m-r
                        C={(cursor+j)%u for j in range(c)} if u else set()
                        cursor+=c
                        sets.append(C)
                    check(all(len(C)==m-r for C,r in zip(sets,rs)))
                    check(len(set().union(*sets))==u)
                    check(m-len(set().union(*sets))==t)
    for p in [2,3,5]:
        m=2
        d=[[0]*m]+[[int(i==j) for j in range(m)] for i in range(m)]
        def mm(A,B): return [[sum(a*b for a,b in zip(row,col))%p for col in zip(*B)] for row in A]
        for vals in product(range(p),repeat=m*m):
            A=[list(vals[i*m:(i+1)*m]) for i in range(m)]
            F0=[[1,0,0]]+[[0]+row for row in A]; F1=A
            H=[[0]+[(A[i][j]-int(i==j))%p for j in range(m)] for i in range(m)]
            check(mm(d,F1)==mm(F0,d))
            check(mm(d,H)==[[(F0[i][j]-int(i==j))%p for j in range(m+1)]for i in range(m+1)])
            check(mm(H,d)==[[(F1[i][j]-int(i==j))%p for j in range(m)]for i in range(m)])
    for L in range(1,33):
        delta=F(L,2)
        for a2 in range(-2,2*L+3):
            a=F(a2,2)
            check(not (0<=a<L and 0<=a+2*delta<L))
        for t in range(L):
            e=F(t,2)
            check(0<=2*e<L)
    from collections import Counter
    for m in range(2,41):
        def stages(last_new):
            ac=[(0,1)]*m+[(1,1)]*m; out=[tuple(ac)]
            for i in range(m):
                kill=m if last_new and i==m-1 else i
                assert ac[kill]==(0,1) and ac[m+i]==(1,1)
                ac[kill]=(0,0);ac[m+i]=(0,1)
                out.append(tuple(ac))
            return out
        A,B=stages(False),stages(True)
        for D in [A,B]:
            for i in range(m):
                check(all(b2<=b1 and d2<=d1 for (b1,d1),(b2,d2) in zip(D[i],D[i+1])))
                check(all(b<=d for b,d in D[i+1]))
            for i,row in enumerate(D):
                check(Counter(row)==Counter({(0,0):i,(0,1):m,(1,1):m-i}))
        for s in range(m+1):
            for t in range(s,m+1):
                if s==0 and t==m:
                    def rank(D):
                        return 1+sum(D[s][j]==D[t][j]==(0,1) for j in range(2*m))
                    check(rank(A)==1 and rank(B)==2)
                else:
                    def histories(D):
                        return Counter(tuple(D[i][j] for i in range(s,t+1))for j in range(2*m))
                    check(histories(A)==histories(B))
    return nchecks

if __name__=='__main__':
    print(run(), 'exact supporting continuation assertions passed')
