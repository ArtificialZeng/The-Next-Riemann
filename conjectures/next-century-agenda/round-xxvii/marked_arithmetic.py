#!/usr/bin/env python3
"""Exact q-series coefficients and descriptive automorphic-mark correlations.

Pure Python 3.12+, no network, no external data. Integer coefficients are exact;
normalizations/logarithms and descriptive weighted sums use floating-point.
"""
import argparse, json, math, time
from pathlib import Path

def sieve(N):
    spf=list(range(N+1))
    for p in range(2, math.isqrt(N)+1):
        if spf[p]==p:
            for j in range(p*p,N+1,p):
                if spf[j]==j: spf[j]=p
    return spf,[p for p in range(2,N+1) if spf[p]==p]

def sigma(N,k,spf):
    a=[0]*(N+1); a[1]=1
    for n in range(2,N+1):
        p=spf[n]; m=n; term=1; pw=1
        while m%p==0:
            m//=p; pw*=p**k; term+=pw
        a[n]=a[m]*term
    return a

def conv_pos(a,b,N):
    """Exact truncation by carry-free Kronecker substitution."""
    a=a[:N+1]; b=b[:N+1]
    if not any(a) or not any(b): return [0]*(N+1)
    bound=min(len(a),len(b))*max(a)*max(b)
    w=max(1,(bound.bit_length()+7)//8)
    A=int.from_bytes(b''.join(v.to_bytes(w,'little') for v in a),'little')
    B=int.from_bytes(b''.join(v.to_bytes(w,'little') for v in b),'little')
    C=(A*B).to_bytes(w*(len(a)+len(b)),'little')
    return [int.from_bytes(C[i*w:(i+1)*w],'little') for i in range(N+1)]

def conv_signed(a,b,N):
    ap=[max(v,0) for v in a]; am=[max(-v,0) for v in a]
    bp=[max(v,0) for v in b]; bm=[max(-v,0) for v in b]
    return [x+y-z-w for x,y,z,w in zip(conv_pos(ap,bp,N),conv_pos(am,bm,N),
                                       conv_pos(ap,bm,N),conv_pos(am,bp,N))]

def tau_coeffs(N,spf):
    # Delta=(E4^3-E6^2)/1728.
    s3=sigma(N,3,spf); s5=sigma(N,5,spf)
    E4=[1]+[240*x for x in s3[1:]]
    B=[0]+[504*x for x in s5[1:]] # E6=1-B
    E43=conv_pos(conv_pos(E4,E4,N),E4,N)
    B2=conv_pos(B,B,N)
    num=[E43[i]-(int(i==0)-2*B[i]+B2[i]) for i in range(N+1)]
    assert all(v%1728==0 for v in num)
    return [v//1728 for v in num]

def e11_coeffs(N):
    # q*eta(q)^2*eta(q^11)^2, with eta(q) here denoting Euler product.
    M=N-1; P=[0]*(M+1); P[0]=1
    j=1
    while j*(3*j-1)//2 <= M:
        for m in (j*(3*j-1)//2,j*(3*j+1)//2):
            if m<=M: P[m]=(-1 if j%2 else 1)
        j+=1
    P2=conv_signed(P,P,M)
    Q=[0]*(M+1)
    for i in range(M//11+1): Q[11*i]=P2[i]
    return [0]+conv_signed(P2,Q,M)

def artin_prime(p):
    # Standard S3 character for splitting field of X^3-2.
    if p in (2,3): return 0 # inertia invariants zero
    if p%3==2: return 0 # transposition
    return 2 if pow(2,(p-1)//3,p)==1 else -1

def point_count_e11(p):
    # E11a1: y^2+y=x^3-x^2-10x-20.
    assert p>2 and p!=11
    return -sum(0 if (D:=(1+4*(x*x*x-x*x-10*x-20))%p)==0
                else (1 if pow(D,(p-1)//2,p)==1 else -1) for x in range(p))

def verify_coeffs(tau,e11,primes,spf):
    assert tau[1:11]==[1,-24,252,-1472,4830,-6048,-16744,84480,-113643,-115920]
    assert e11[1:12]==[1,-2,-1,2,1,2,-2,0,-2,-2,1]
    checks=0
    for p in primes:
        if 2<p<200 and p!=11:
            assert point_count_e11(p)==e11[p], (p,point_count_e11(p),e11[p]); checks+=1
        if p*p<len(tau):
            assert tau[p*p]==tau[p]**2-p**11
            assert e11[p*p]==e11[p]**2-(p if p!=11 else 0)
            checks+=2
    for n in range(2,min(len(tau),10000)):
        p=spf[n]; t=n; pk=1
        while t%p==0:t//=p;pk*=p
        if t>1:
            assert tau[n]==tau[t]*tau[pk]
            assert e11[n]==e11[t]*e11[pk]
            checks+=2
    return checks

def marks(N,primes,tau,e11):
    out={k:[0.0]*(N+1) for k in ('trivial','S3','Delta','E11')}
    for p in primes:
        lp=math.log(p); a=artin_prime(p)
        # Unit-normalized Satake trace. Good-prime powers satisfy Newton recurrence
        # S_m=t*S_(m-1)-S_(m-2), S_0=2, S_1=t.
        t_delta=tau[p]/p**5.5; t_e=e11[p]/math.sqrt(p)
        d0,d1=2.0,t_delta; e0,e1=2.0,t_e
        q=p;m=1
        while q<=N:
            out['trivial'][q]=lp
            out['S3'][q]=lp*(0 if p in (2,3) else 2 if a==2 or (a==0 and m%2==0) or (a==-1 and m%3==0) else a)
            out['Delta'][q]=lp*d1
            out['E11'][q]=lp*(t_e**m if p==11 else e1)
            d0,d1=d1,t_delta*d1-d0
            e0,e1=e1,t_e*e1-e0
            q*=p;m+=1
    return out

def is_prime64(n):
    """Deterministic Miller-Rabin for n<2**64."""
    assert 0<=n<2**64
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        v=pow(a,d,n)
        if v in (1,n-1):continue
        for _ in range(s-1):
            v=v*v%n
            if v==n-1:break
        else:return False
    return True

def norm_locus(N,primes):
    # Independent range n<=N; f values can grow to 4N^2+27.
    maxvalue=4*N*N+27; assert maxvalue<2**64
    assert primes[-1]**3>maxvalue
    oddpowers={}
    for p in primes:
        q=p**3;m=3
        if q>maxvalue:break
        while q<=maxvalue:
            oddpowers[q]=(p,m); q*=p*p;m+=2
    result={}
    for c in (1,4):
        X=N; counts={}; prime_sum=0.0; marked=0.0
        examples=[]; pp=[]
        for n in range(1,X+1):
            v=c*n*n+27
            if is_prime64(v):pm=(v,1)
            else:pm=oddpowers.get(v)
            if pm is None:continue
            p,m=pm; a=artin_prime(p)
            trace=0 if p in (2,3) else 2 if a==2 or (a==0 and m%2==0) or (a==-1 and m%3==0) else a
            if m==1:
                assert a==2 and p>3
                prime_sum+=math.log(p)
                if len(examples)<10:examples.append([n,p])
            else: pp.append([n,p,m,trace])
            counts[str(m)]=counts.get(str(m),0)+1
            marked+=trace*math.log(p)
        result[str(c)]={'n_max':X,'max_polynomial_value':c*X*X+27,
                        'prime_power_exponent_counts':counts,'prime_examples':examples,
                        'higher_power_cases':pp,'prime_log_sum':prime_sum,'marked_sum':marked,
                        'marked_minus_twice_prime_log_sum':marked-2*prime_sum}
    return result

PAIR_MARKS=[('trivial','trivial'),('S3','trivial'),('Delta','trivial'),('E11','trivial'),
            ('S3','S3'),('Delta','Delta'),('E11','E11'),('S3','Delta'),('S3','E11'),('Delta','E11')]

def summarize_pairs(support,marks,spf,scale,interval_points=None):
    pp=sum(spf[n]!=n or spf[m]!=m for n,m in support)
    sums={f'{a}:{b}':math.fsum(marks[a][n]*marks[b][m] for n,m in support) for a,b in PAIR_MARKS}
    prime={f'{a}:{b}':math.fsum(marks[a][n]*marks[b][m] for n,m in support if spf[n]==n and spf[m]==m) for a,b in PAIR_MARKS}
    row={'prime_power_pairs':len(support),'proper_power_pairs':pp,
         'weighted_sum_over_X':{k:v/scale for k,v in sums.items()},
         'prime_only_weighted_sum_over_X':{k:v/scale for k,v in prime.items()}}
    if interval_points:
        row['number_interval_points']=interval_points
        row['weighted_sum_over_interval_points']={k:v/interval_points for k,v in sums.items()}
    return row

def correlations(X,marks,spf,shifts):
    return [dict(shift=h,**summarize_pairs([(n,n+h) for n in range(2,X-h+1)
                 if marks['trivial'][n] and marks['trivial'][n+h]],marks,spf,X)) for h in shifts]

def extra_experiments(X,marks,spf):
    goldbach=[]
    for N in (10000,50000,100000):
        if N>X:continue
        for label,lo,hi in (('full',2,N-2),('central_thirds',(N+2)//3,2*N//3)):
            support=[(n,N-n) for n in range(lo,hi+1) if marks['trivial'][n] and marks['trivial'][N-n]]
            goldbach.append(dict(N=N,interval=label,lo=lo,hi=hi,
                **summarize_pairs(support,marks,spf,N,hi-lo+1)))
    cylinders=[]
    for modulus in (3,5,12):
        for residue in range(modulus):
            nlist=range(2+((residue-2)%modulus),X-6+1,modulus)
            support=[(n,n+6) for n in nlist if marks['trivial'][n] and marks['trivial'][n+6]]
            cylinders.append(dict(shift=6,modulus=modulus,residue=residue,
                **summarize_pairs(support,marks,spf,X,len(nlist))))
    return {'X':X,'ordered_goldbach_pairs':goldbach,'shift6_cylinders':cylinders}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--X',type=int,default=100000)
    ap.add_argument('--output',default='marked_arithmetic_data.json'); ap.add_argument('--extra-output');args=ap.parse_args()
    X=args.X; start=time.monotonic(); assert X>=1000
    spf,primes=sieve(X)
    t=tau_coeffs(X,spf); e=e11_coeffs(X); checks=verify_coeffs(t,e,primes,spf)
    mark=marks(X,primes,t,e)
    if args.extra_output:
        Path(args.extra_output).write_text(json.dumps(extra_experiments(X,mark,spf),indent=2)+'\n')
    d={'X':X,'prime_count':len(primes),'exact_coefficient_checks':checks,
       'norm_locus':norm_locus(X,primes),
       'one_point_weighted_sum_over_X':{k:math.fsum(v)/X for k,v in mark.items()},
       'correlations':correlations(X,mark,spf,[1,2,4,6,12,30,60,210]),
       'coefficient_examples':{str(p):{'S3':artin_prime(p),'tau':t[p],'a_E11':e[p]} for p in primes[:20]},
       'runtime_seconds':round(time.monotonic()-start,3)}
    Path(args.output).write_text(json.dumps(d,indent=2)+'\n')
    print(json.dumps({'X':X,'prime_count':len(primes),'checks':checks,'runtime_seconds':d['runtime_seconds'],'output':args.output},indent=2))
if __name__=='__main__': main()
