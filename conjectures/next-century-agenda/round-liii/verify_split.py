from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb

def run():
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    def indices(mask):
        while mask:
            bit=mask & -mask
            yield bit.bit_length()-1
            mask^=bit
    def tensor(C,D):
        m=len(D);out=[]
        for i,(p,a,b) in enumerate(C):
            for j,(q,c,d) in enumerate(D):
                mask=0
                for u in indices(b):mask^=1<<(u*m+j)
                for v in indices(d):mask^=1<<(i*m+v)
                out.append((p+q,a+c,mask))
        return out
    def factor(s):
        x=[(0,-9*s,0),(0,-9*s,0),(1,0,3),(1,16*s,3)]
        y=[(0,-s,0),(1,s,0)]
        return tensor(x,y)
    def reduction(C):
        order=sorted(range(len(C)),key=lambda i:(C[i][1],C[i][0],i))
        pos={i:r for r,i in enumerate(order)}
        low_to_col={};birth=set();bars=Counter()
        for j,old in enumerate(order):
            p,a,b=C[old]
            for i in indices(b):ck(C[i][1]<a and C[i][0]==p-1)
            z=0
            for i in indices(b):z^=1<<pos[i]
            while z:
                i=z.bit_length()-1
                if i not in low_to_col:break
                z^=low_to_col[i]
            if not z:birth.add(j)
            else:
                i=z.bit_length()-1
                ck(i in birth)
                birth.remove(i)
                low_to_col[i]=z
                deg,lo,_=C[order[i]]
                if lo<a:bars[deg,lo,a]+=1
        for i in birth:
            deg,lo,_=C[order[i]];bars[deg,lo,None]+=1
        return bars
    def fbar(s):
        return Counter({(0,-10*s,None):1,(1,-8*s,None):1,
                        (1,15*s,None):1,(2,17*s,None):1,
                        (0,-10*s,-s):1,(1,-8*s,s):1})
    def bt(C,D):
        out=Counter()
        for (p,a,b),c in C.items():
            for (q,u,v),d in D.items():
                n=c*d;g=p+q;w=a+u
                if b is None and v is None:out[g,w,None]+=n
                elif b is None:out[g,w,a+v]+=n
                elif v is None:out[g,w,b+u]+=n
                else:
                    L=min(b-a,v-u);M=max(b-a,v-u)
                    out[g,w,w+L]+=n;out[g+1,w+M,w+M+L]+=n
        return out
    for s in range(1,9):
        ck(reduction(factor(s))==fbar(s))
    scales=[(1,1),(1,2),(2,3),(3,1),(1,1,1),(1,2,3),(3,1,2),(2,2,3),(1,2,2,3)]
    for ss in scales:
        C=[(0,0,0)];B=Counter({(0,0,None):1})
        for s in ss:C=tensor(C,factor(s));B=bt(B,fbar(s))
        n=len(ss)
        ck(reduction(C)==B)
        ck(sum(c for (d,b,e),c in B.items() if e is None)==4**n)
        ck(sum(c for (d,b,e),c in B.items() if e is not None)==(8**n-4**n)//2)
        ck(max(e-b for (d,b,e) in B if e is not None)==9*max(ss))
        ck(next(b for (d,b,e) in B if d==2*n and e is None)-next(b for (d,b,e) in B if d==0 and e is None)==27*sum(ss))
        for L in range(0,9*max(ss)+2):
            r=sum(9*s>L for s in ss)
            ck(sum(c for (d,b,e),c in B.items() if e is not None and e-b>L)==4**n*(2**r-1)//2)
            for d in range(2*n):
                ck(sum(c for (g,b,e),c in B.items() if g==d and e is not None and e-b>L)==(2**r-1)*comb(2*n-1,d))
        for j in range(1,5):
            Cs=[(d,j*b,m) for d,b,m in C]
            expect=Counter({(d,j*b,None if e is None else j*e):c for (d,b,e),c in B.items()})
            ck(reduction(Cs)==expect)
        P=Counter();Q=Counter()
        for d,a,m in C:P[a]+=(-1)**d
        for (d,a,b),c in B.items():
            Q[a]+=c*((-1)**d)
            if b is not None:Q[b]-=c*((-1)**d)
        ck(all(P[a]==Q[a] for a in set(P)|set(Q)))
    vals=[]
    for u in (F(1),F(-1),F(-1,4)):
        vals.append((2*u*u+u-1,4-8*u*u-u))
    ck(vals==[(F(2),F(-5)),(F(0),F(-3)),(F(-9,8),F(15,4))])
    for j in range(-400,401):
        u=F(j,400)
        ck(abs(4-8*u*u-u)<=5)
    orig=bt(fbar(1),fbar(1));scaled=bt(fbar(F(2)),fbar(F(1,2)))
    for B,N in ((orig,24),(scaled,8)):
        ck(sum(c for (d,b,e),c in B.items() if e is not None and e-b>F(27,4))==N)
        ck(sum(c for (d,b,e),c in B.items() if e is None)==16)
    return count
if __name__=='__main__':
    print(run(),'exact split Floer algebra supporting checks passed.')
