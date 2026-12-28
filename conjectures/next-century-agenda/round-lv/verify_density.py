from itertools import combinations,product,permutations,combinations_with_replacement
from functools import lru_cache
from fractions import Fraction
from collections import Counter
from math import factorial,prod

def run():
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    def indep(A):
        r=len(A);A=list(A);j=0
        for i in range(r):
            a=next((a for a in range(j,r)if A[a]>>i&1),None)
            if a is None:continue
            A[a],A[j]=A[j],A[a]
            for b in range(j+1,r):
                if A[b]>>i&1:A[b]^=A[j]
            j+=1
        return j==r
    def graphic(edges):
        P=list(range(4))
        def root(x):
            while P[x]!=x:x=P[x]
            return x
        for a,b in edges:
            a,b=root(a),root(b)
            if a==b:return False
            P[a]=b
        return True
    def bases(r,cols,isb):
        return [sum(1<<i for i in I)for I in combinations(range(r*r),r)if isb([cols[i]for i in I])]
    def rows(r):return [((1<<r)-1)<<(r*i)for i in range(r)]
    def rec(r,B):
        n=r*r;full=(1<<n)-1;by=[[m for m in B if m>>i&1]for i in range(n)]
        @lru_cache(None)
        def f(mask):
            if not mask:return 1
            i=(mask&-mask).bit_length()-1
            return sum(f(mask^b)for b in by[i]if b&mask==b)
        return f(full)
    def profile(r,B):
        n=r*r;full=(1<<n)-1;R=rows(r)
        comp=[c for c in product(range(r+1),repeat=r)if sum(c)==r]
        idx={c:i for i,c in enumerate(comp)};arr=[[]for _ in comp]
        for b in B:arr[idx[tuple((b&x).bit_count()for x in R)]].append(b)
        nvalid=total=0
        for typ in combinations_with_replacement(range(len(comp)),r):
            if any(sum(comp[c][i]for c in typ)!=r for i in range(r)):continue
            total+=1;ls=sorted((arr[i]for i in typ),key=len);S=set(ls[-1])
            def f(k,used):
                if k==r-1:return(full^used)in S
                return any(not(b&used)and f(k+1,used|b)for b in ls[k])
            valid=f(0,0);ck(valid);nvalid+=valid
        ck(nvalid==total);ck(total=={3:10,4:465}[r])
    def model(r,cols,isb,expected):
        B=bases(r,cols,isb);R=rows(r);ck(all(x in B for x in R))
        den=rec(r,B)*factorial(r);RB=[b for b in B if all((b&x).bit_count()==1 for x in R)]
        num=rec(r,RB)*factorial(r);ck((len(B),den,num)==expected);profile(r,B);return B
    C=[(0,1),(0,2),(0,3),(0,1),(1,2),(1,3),(0,2),(1,2),(2,3)]
    model(3,C,graphic,(49,288,24))
    C=[1,2,4,3,5,7,6,1,2];model(3,C,indep,(56,480,48));model(3,C,lambda seq:indep(seq)or set(seq)=={3,5,6},(57,504,48))
    C=[1,5,6,4,2,5,4,3,6];model(3,C,indep,(50,384,24))
    F={frozenset((i,3+j,6+(i+j)%3))for i in range(3)for j in range(3)}
    for a,b in combinations(F,2):ck(len(a&b)<=1)
    ck(sum(not(a&b)for a,b in combinations(F,2))==9);ck(sum(not(a&b or a&c or b&c)for a,b,c in combinations(F,3))==3)
    model(3,list(range(9)),lambda seq:frozenset(seq)not in F,(75,1176,36));ck(Fraction(3,98)<Fraction(1,18))
    C=[0,2,4,6,1,3,5,7]*2;pairs=[{2*i,2*i+1}for i in range(4)]
    VF={frozenset(pairs[i]|pairs[j])for i,j in combinations(range(4),2)if(i,j)!=(2,3)}
    for a,b in combinations(VF,2):ck(len(a&b)<=2)
    model(4,C,lambda seq:len(set(seq))==4 and frozenset(seq)not in VF,(1040,8724480,27840))
    vec=[(1<<i)if j==0 else(15^(1<<i))for i in range(4)for j in range(2)]
    model(4,[vec[i]for i in C],indep,(896,4945920,25920))
    F4={frozenset(4*i+j[i]for i in range(4))for j in product(range(4),repeat=4)if sum(j)%4==0}
    for a,b in combinations(F4,2):ck(len(a&b)<=2)
    model(4,list(range(16)),lambda seq:frozenset(seq)not in F4,(1756,54738648,110592))
    C=((1,5,6),(4,2,5),(4,3,6));found=[None]
    for t in(1,2):
        yes=[]
        for a,b,c in product(range(3),repeat=3):
            chosen=[a,b,c];D=[[],[],[]]
            for i in range(3):
                for j,x in enumerate(C[i]):
                    moved=(j==chosen[i])if t==1 else(j!=chosen[i]);dest=(0,2,1)[i]if moved else(1,0,2)[i];D[dest].append(x)
            if all(indep(d)for d in D):yes.append((a,b,c))
        found.append(yes)
    ck(found[1]==[(0,0,0),(1,2,1),(2,1,2)])
    ck(found[2]==[(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(1,0,1),(1,0,2),(1,1,1),(1,1,2),(1,2,1),(2,1,2)])
    ck(len(found[1])**2<len(found[2]));ck(Fraction(3,27)**2<Fraction(11,27));ck(Fraction(2,4)**2<1)
    C=[1,2,4,1,6,3,1,2,4];B=bases(3,C,indep);D=(1<<2)|(1<<5)|(1<<7)
    ck(D in B);ck(all((D&R).bit_count()==1 for R in rows(3)));full=(1<<9)-1
    ck(not any(not b&D and(full^D^b)in B for b in B))
    RB=[b for b in B if all((b&R).bit_count()==1 for R in rows(3))];ck(rec(3,RB)>0)
    for r,latin in((2,2),(3,12),(4,576)):
        P=list(permutations(range(r)));D=Counter()
        for ps in product(P,repeat=r):
            q=[0]*(r*r)
            for p in ps:
                for i,j in enumerate(p):q[r*i+j]+=1
            D[tuple(q)]+=1
        ck(sum(D.values())==factorial(r)**r);ck(D[(1,)*(r*r)]==latin);ck(len(D)=={2:3,3:55,4:10147}[r]);U=0
        for q,a in D.items():
            ck(all(sum(q[r*i+j]for j in range(r))==r for i in range(r)))
            ck(all(sum(q[r*i+j]for i in range(r))==r for j in range(r)))
            u=factorial(r)**r//prod(factorial(x)for x in q);ck(u>=a);U+=u
        ck(U==factorial(r*r)//factorial(r)**r);ck(Fraction(factorial(r)**r,U)==Fraction(factorial(r)**(2*r),factorial(r*r)))
    # Independent test of fixed-Q cyclic component and color-count comparison.
    for p in (3,5,7,11):
        for j,h in combinations(range(p),2):
            for mask in range(1<<p):
                S={i for i in range(p)if mask>>i&1}
                ck(({(i+j)%p for i in S}=={(i+h)%p for i in S})==(len(S) in (0,p)))
    cl=(0,0,1,1,2,3)
    B=[frozenset((i,j,k))for i,j in combinations(range(6),2)for k in range(6,9)if cl[i]!=cl[j]]
    V=[(a,b,frozenset(range(9))-a-b)for a in B for b in B if not a&b and frozenset(range(9))-a-b in B]
    ck(len(V)==360)
    for C,expected in [(((0,2,6),(1,3,7),(4,5,8)),24),(((0,2,6),(1,4,7),(3,5,8)),30)]:
        ck(sum(all(len(set(a)&b)==1 for a in C for b in v)for v in V)==expected)
    return count
if __name__=='__main__':print(run())
