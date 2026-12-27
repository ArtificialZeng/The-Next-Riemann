#!/usr/bin/env python3
"""Exact prime-power census, Gaussian congruences and independent point-count checks."""
import argparse,json,math

def isprime(n):
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def iroot(n,k):
    lo,hi=1,1<<( (n.bit_length()+k-1)//k )
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**k<=n:lo=mid
        else:hi=mid-1
    return lo

def pp(n):
    if isprime(n):return n,1
    for k in range(3,n.bit_length(),2):
        a=iroot(n,k)
        if a**k==n and isprime(a):return a,k
    return None

def trace(p):
    return -sum(0 if (a:=(x*x*x-x)%p)==0 else (1 if pow(a,(p-1)//2,p)==1 else -1) for x in range(p))

def run(X):
    assert X*X+1<2**64
    sums={str(j):[] for j in range(1,9)}
    census={str(r):0 for r in range(4)}; primes=[];powers=[]; checks=0
    logsum=[];trace_sign={"+2":0,"-2":0}
    for n in range(1,X+1):
        P=n*n+1
        pm=pp(P) if n%2==0 else ((2,1) if n==1 else None)
        if pm is None:continue
        p,m=pm
        if m!=1:powers.append([n,p,m]);continue
        if p==2:continue # excluded bad place
        primes.append(n);census[str(n%4)]+=1
        a=(-1)**(n//2);b=n
        assert a*a+b*b==p and (a+b-1)%4==0;checks+=2
        if p<=100000:assert trace(p)==2*a;checks+=1
        trace_sign['+2' if a==1 else '-2']+=1
        logsum.append(math.log(p)); u,v=1,0
        for j in range(1,9):
            u,v=u*a-v*b,u*b+v*a
            sums[str(j)].append(2*u*math.log(p)/(p**(j/2)))
    assert not powers,"Update marked sums if proper powers found"
    return {"X":X,"good_prime_count":len(primes),"proper_prime_powers":powers,"bad_prime_n":1,"residue_classes_mod4":census,"trace_sign":trace_sign,"exact_checks":checks,"point_count_checks":sum(n*n+1<=100000 for n in primes),"sum_log_p":math.fsum(logsum),"marked_sums_prime_only":{k:math.fsum(v) for k,v in sums.items()},"marked_means_divided_by_X":{k:math.fsum(v)/X for k,v in sums.items()},"all_prime_n":primes}

if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--X',type=int,default=100000);pa.add_argument('--output',default='cm_norm_locus.json');a=pa.parse_args()
    data=run(a.X)
    with open(a.output,'w') as f:json.dump(data,f,indent=2)
    print(json.dumps({k:v for k,v in data.items() if k!='all_prime_n'},indent=2))
