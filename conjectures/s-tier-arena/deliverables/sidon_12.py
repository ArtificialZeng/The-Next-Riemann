"""Exact finite checks for the phase-hiding subcode theorem. Python 3.10+."""
from itertools import combinations,product
from fractions import Fraction as F
from collections import Counter

def multiply(x,y,m,poly):
    a=0
    while y:
        if y&1:a^=x
        x<<=1
        if x>>m:x^=poly
        y>>=1
    return a

def graph(m,poly):
    def mul(a,b):return multiply(a,b,m,poly)
    s=range(1<<m)
    assert all(mul(x,y) for x in s if x for y in s if y)
    S=[x+(mul(mul(x,x),x)<<m) for x in s]
    vals={x^y for x,y in combinations(S,2)}
    assert len(vals)==len(S)*(len(S)-1)//2
    by_sum=Counter(a^b^c for a,b,c in combinations(S,3))
    six=sum(n*(n-1)//2 for n in by_sum.values())//10
    print('m',m,'size',len(S),'different pair sums',len(vals),'six-sets with XOR zero',six)
    if m<=4:
        assert sum(a^b^c^d^e^f==0 for a,b,c,d,e,f in combinations(S,6))==six

def patterns(k,omit=None):
    admissible=bad=0
    for z in product((0,1),repeat=k):
        if omit is not None and (sum(z)-(z[omit] if omit>=0 else 0))%2:continue
        admissible+=1
        steps=[z[i]^z[(i+1)%k] for i in range(k-(k%2))]
        bad+=int(any(steps[::2]) and any(steps[1::2]))
    return F(bad,admissible)

def arithmetic():
    assert patterns(4)==F(5,8) and patterns(6)==F(25,32) and patterns(7)==F(49,64)
    assert patterns(6,-1)==F(9,16)
    q=[patterns(7,j) for j in range(7)]
    assert min(q)==F(21,32)
    print('six dependent',patterns(6,-1),'seven dependent',*(str(a) for a in q))
    for j,b in [(4,F(5,8)),(6,F(25,32)),(7,F(49,64)),(4,F(9,16)),(5,F(21,32))]:
        assert (4/(27*b*(1-b)**2))**2>F(32,27)**(j-1)
    # At delta=1/3 this is exactly the entropy comparison after exponentiation.
    print('rational endpoint comparisons pass')

if __name__=='__main__':
    for m,poly in [(2,7),(3,11),(4,19),(5,37),(6,67),(7,131),(8,283)]:graph(m,poly)
    arithmetic()
