<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->
# Round LXXXVII · Six-gate audit and independent finite screen

1. **Survival: fail.** For every C>0, every odd n>4C² rules out linear pricing, without even charging the exponential factor. Balanced majority has no rare-event loophole.
2. **Native formulation: pass.** Binary vector spaces, linear bases, cosets, actual normalized real characters, Parseval and spectral/edge influence equivalence. No protocol oracle. A single reused point always fits the capacity.
3. **Calibration: pass as a negative result.** In dimension 2m+1 the minimum monochromatic codimension is exactly m+1. The corresponding exact conical cost is at least (m+1)/2. No equality for the optimized conical cost is asserted.
4. **Two projections: proved but unusable universally.** The entropy code uses the packing budget. A change of linear frame and a cheap frequency give the affine log-rank projection. Neither argument invokes the contradiction.
5. **Comparator boundary: no nomination.** The positive conical comparison is not a new entropy theorem. The spectral price is different and fails even when dropping the load and character tests. This is not an impossibility claim for signed or approximate decompositions.
6. **Kernel:** see [full transcript](verification.txt). Numbers from the following independent replay are not imported into Lean.

## Reading the output

Exhaustion means all 65,812 functions for n=1 through 4. The truth-table bit at x records the Boolean value there. Walsh numerators W use sign 1−2f. Every input is checked by integer Parseval and the undirected edge boundary B: influence is 2B/N, N=2ⁿ. Entropy decimals are descriptive; the small-cube H≤8I check clears logarithms by integer products. Sparsity-one cases are outside that ratio screen.

Two distinct diagnostics must not be conflated:

* **FREQ** addresses the actual proposal. For each active frequency, minimize d independently inside the chosen minority fibre and one character level. This drops capacity, so it is a lower bound. Up to n=6 the single-frequency minima are exact. At larger n the larger level has size (|T|+|W[a]|/2)/2 inside T; take a power-of-two size bound. Reusing a minority singleton gives a feasible first-moment upper bound. For any c this upper bound must be multiplied by exp(n/(1+log₂s)^c) to bound the full price. Lower bounds already apply without that penalty. A minimum-weight basis on the dual side minimizes frame influence by linear matroid greedy. We do not claim to optimize the coupled assignment.
* **EXHAUST / TARGET** also screen the spatial partition comparator. For each cap and fibre mask remove a flat containing its least point and recurse, charging |A|·codim(A); divide by N. The optimum for the mean and the optimum for the cap can be attained together through n=4; this finite fact gives no general theorem. Above n=4 we certify feasible partitions and lower bounds, not optimality except completed exact DP or matching bounds. Denominator granularity bounds the cap because each coset indicator has Walsh denominators dividing 2^codim and converting a side to signs multiplies nonconstant coefficients by two. A node-limited DP returning None is inconclusive.

At n=4 the largest relaxed marked ratio to coordinate influence was 15/8; 37,408 of 65,504 functions with s≥2 already exceed one. For majority at n=1001 the ratio lower bound exceeds 19 exactly. These are first-moment tests, not a floating-point test of unspecified constants.

The IP minority bound uses the split quadratic q=x·y. A constant m-flat would have Lagrangian direction for the polar form. On that direction only one coset can have constant q, since the polar pairing separates cosets. All other cosets cancel in the sign sum, whose total is +2^m; the constant coset therefore cannot have q=1. Fixing any nonzero x and imposing x·y=1 attains dimension m−1 on the minority side. For strict majority the smaller side in even dimension also requires codimension ≥n/2+1, since its weights are >n/2.

[HI and Sort](https://www.cs.cmu.edu/~odonnell/papers/pdt-composition.pdf) test the Kushilevitz/Nisan–Wigderson line at the base gadget and small substitutions, not the entire 36-bit iterate. [GPW-style pointers](https://arxiv.org/abs/1506.04719) use a restricted 2×2 alphabet (only cross-column pointers). These are not claims that general communication separations are XOR lower bounds. [Mande–Sanyal](https://arxiv.org/abs/2008.00266) motivates the address tests and unordered pair-fold histograms. [Hod](https://arxiv.org/abs/1711.00762) motivates the finite lexicographic, dual and NAND approximants, not a reproduction of limiting constants. The pinned inner block in the 12-bit recursive Tribes test is set to one. No random seed, external data, or third-party package is needed.

## replay.py · Python 3.11+, assertions enabled

```python
#!/usr/bin/env python3
if not __debug__: raise RuntimeError("Run with assertions enabled")
from collections import Counter,defaultdict
from itertools import combinations,product
from fractions import Fraction
from math import comb,isqrt,log2
from functools import lru_cache

def walsh(n,S):
 N=1<<n;w=[1-2*((S>>x)&1) for x in range(N)];h=1
 while h<N:
  for i in range(0,N,2*h):
   for j in range(i,i+h):a,b=w[j],w[j+h];w[j],w[j+h]=a+b,a-b
  h*=2
 assert sum(t*t for t in w)==N*N
 I=sum(t*t*x.bit_count() for x,t in enumerate(w))
 B=sum(((S>>x)^(S>>(x^(1<<j))))&1 for x in range(N) for j in range(n) if x<x^(1<<j))
 assert I==2*B*N
 return w,B

def points(S):
 while S:
  a=S&-S;yield a.bit_length()-1;S^=a

def dim(A):
 assert A;v=min(A);D={x^v for x in A}
 assert len(D)&(len(D)-1)==0 and all(a^b in D for a in D for b in D)
 return len(D).bit_length()-1

def allflats(n):
 N=1<<n;subspaces={frozenset([0])};layer=set(subspaces)
 for d in range(n):
  nex=set()
  for L in layer:
   for a in range(1,N):
    if a not in L:nex.add(L|frozenset(a^x for x in L))
  layer=nex;subspaces|=layer
 flats={}
 for L in subspaces:
  unseen=set(range(N));d=len(L).bit_length()-1
  while unseen:
   x=min(unseen);A={x^a for a in L};unseen-=A
   flats[sum(1<<a for a in A)]=d
 return flats

def exact_dp_all(n,F):
 N=1<<n;U=(1<<N)-1
 by=[[] for _ in range(N)]
 for A,d in F.items():
  for a in points(A):by[a].append((A,d,(n-d)*A.bit_count()))
 cost=[[10**9]*(U+1) for _ in range(n+1)]
 for c in cost:c[0]=0
 for S in range(1,U+1):
  a=(S&-S).bit_length()-1
  for A,d,v in by[a]:
   if S&A!=A:continue
   T=S^A
   for c in range(n-d,n+1):
    cost[c][S]=min(cost[c][S],v+cost[c][T])
 return cost

def minority(n,S):
 N=1<<n;U=(1<<N)-1
 a=S.bit_count()
 if a<N-a:return [S]
 if a>N-a:return [U^S]
 return [S,U^S]

def entropy_le_integer(n,w,B,C):
 N=1<<n;Q=N*N;rhs=2*n*Q-C*2*B*N
 if rhs<=0:return True
 histogram=Counter(t*t for t in w if t)
 p=1
 for z,k in histogram.items():p*=z**(z*k)
 return p>=1<<rhs

def fwht(w):
 w=w.copy();h=1
 while h<len(w):
  for i in range(0,len(w),2*h):
   for j in range(i,i+h):
    a,b=w[j],w[j+h];w[j],w[j+h]=a+b,a-b
  h*=2
 return w

def min_basis_influence_num(n,W):
 # Each vector q has cost sum_a W[a]^2 [a dot q=1]; greedy min-weight basis.
 N=1<<n;weight=[(N*N-z)//2 for z in fwht([w*w for w in W])]
 basis={0};cost=0;chosen=[]
 for q in sorted(range(1,N),key=lambda q:(weight[q],q)):
  if q not in basis:
   chosen.append(q);cost+=weight[q];basis|={v^q for v in basis}
   if len(basis)==N:break
 assert len(chosen)==n
 return cost

def const_on_flat(A,a):
 x=next(points(A));z=parity(a&x)
 return all(parity(a&y)==z for y in points(A))

def exact_frequency_dp(n,F):
 N=1<<n;U=(1<<N)-1
 allD=[]
 for a in range(1,N):
  D=[n+1]*(U+1)
  for A,d in F.items():
   if const_on_flat(A,a):D[A]=n-d
  # Subset-min transform: D[S] is min codim among all constant-a flats contained in S.
  for t in range(N):
   b=1<<t
   for A in range(0,U+1,2*b):
    for z in range(A,A+b):
     if D[z]<D[z+b]:D[z+b]=D[z]
  allD.append(D)
 return allD

def small_freq_lower(n,W,opts,D):
 return min(sum(W[a]*W[a]*D[a-1][T] for a in range(1,1<<n) if W[a]) for T in opts)

def exhaust_small():
 for n in range(1,5):
  N=1<<n;F=allflats(n);D=exact_dp_all(n,F);U=(1<<N)-1;DF=exact_frequency_dp(n,F)
  maxfreq=Fraction(0);maxfreqmin=Fraction(0);maxsingleton=Fraction(0);maxsingletonmin=Fraction(0);worstfreq=0;worstfreqmin=0;freq_viols=0;freqmin_viols=0
  nfun=2**N;nnon=0;maxratio=Fraction(0);maxcapratio=Fraction(0);meanmax=[];capmax=[];hcache={};maxregret=0;pareto_hist=Counter();bound_viols=Counter();maxH=0.0
  for S in range(U+1):
   W,B=walsh(n,S);s=sum(bool(w) for w in W)
   opts=minority(n,S);d=min(next(c for c in range(n+1) if D[c][A]<10**9) for A in opts);v=min(D[n][A] for A in opts)
   v_at_d=min(D[d][A] for A in opts);assert v_at_d>=v
   maxregret=max(maxregret,v_at_d-v)
   Pareto=tuple((c,min(D[c][A] for A in opts)) for c in range(n+1) if min(D[c][A] for A in opts)<10**9 and (c==0 or min(D[c][A] for A in opts)<min(D[c-1][A] for A in opts)))
   pareto_hist[len(Pareto)]+=1
   if s<2:continue
   nnon+=1
   flo=small_freq_lower(n,W,opts,DF);fup=n*(N*N-W[0]*W[0]);ib=2*B*N;ibmin=min_basis_influence_num(n,W)
   assert flo<=fup and 0<ibmin<=ib
   rr=Fraction(flo,ib);rrmin=Fraction(flo,ibmin)
   if rr>maxfreq:maxfreq=rr;worstfreq=S
   if rrmin>maxfreqmin:maxfreqmin=rrmin;worstfreqmin=S
   maxsingleton=max(maxsingleton,Fraction(fup,ib));maxsingletonmin=max(maxsingletonmin,Fraction(fup,ibmin))
   freq_viols+=rr>1;freqmin_viols+=rrmin>1
   r=Fraction(v,2*B)
   if r>maxratio:maxratio=r;meanmax=[S]
   elif r==maxratio:meanmax.append(S)
   rc=Fraction(d,(s-1).bit_length())
   if rc>maxcapratio:maxcapratio=rc;capmax=[S]
   elif rc==maxcapratio:capmax.append(S)
   # Test simultaneous mean<=I and cap<=ceil(log2 s); exact, not conjecture's unspecified constants.
   if min(D[min(n,(s-1).bit_length())][A] for A in opts)>2*B:bound_viols['C1_ceillog']+=1
   key=tuple(sorted(Counter(t*t for t in W if t).items())),B
   if key not in hcache:hcache[key]=entropy_le_integer(n,W,B,8)
   assert hcache[key]
   H=2*n-sum(w*w*log2(w*w) for w in W if w)/(N*N)
   maxH=max(maxH,H/(2*B/N))
  print('EXHAUST',n,'affine_flats',len(F),'functions',nfun,'s>=2',nnon,'max_mean_over_I',maxratio,'mean_argmin_mask',min(meanmax,default=0),'mean_ties',len(meanmax),'max_cap_over_ceil_log_s',maxcapratio,'cap_argmin_mask',min(capmax,default=0),'cap_ties',len(capmax),'max_cost_regret_at_min_cap',maxregret,'Pareto_lengths',dict(pareto_hist),'C1_ceil_violations',dict(bound_viols),'H<=8I_integer_classes',len(hcache),'max_H_over_I_decimal',round(maxH,9),flush=True)
  print('FREQ_EXHAUST',n,'max_ignoring_capacity_ratio_standard',maxfreq,'mask',worstfreq,'max_ratio_min_basis',maxfreqmin,'mask',worstfreqmin,'feasible_singleton_max_ratio_standard',maxsingleton,'min_basis',maxsingletonmin,'lower_ratio_gt1',freq_viols,'min_basis_gt1',freqmin_viols,flush=True)
 print('EXHAUST TOTAL',sum(2**(2**n) for n in range(1,5)),flush=True)

def mask(n,f):return sum(1<<x for x in range(1<<n) if f(x))
def b(x,i):return (x>>i)&1
def parity(x):return x.bit_count()%2
def andn(n,x):return x==(1<<n)-1
def orn(n,x):return x!=0
def block(n,m,x):return [(x>>(i*m))&((1<<m)-1) for i in range(n)]
def majority(n,x):return x.bit_count()>n//2
def IP(m,x):return parity((x&((1<<m)-1))&(x>>m))
def addr(a,x):return b(x,a+(x&((1<<a)-1)))
def tribes(t,w,x):return any(andn(w,y) for y in block(t,w,x))
def compose(f,g,outer,inner,x):
 return f(sum(int(g(y))<<i for i,y in enumerate(block(outer,inner,x))))
# Exact published HI Fourier polynomial, convention h(0)=0.
HI_TRIPLES=['123','124','136','145','156','235','246','256','345','346']
HI_MASK=[sum(1<<(int(j)-1) for j in t) for t in HI_TRIPLES]
def HI(x):
 ch=lambda S:1-2*parity(x&S)
 y=-sum(ch(1<<i) for i in range(6))+sum(ch(t) for t in HI_MASK)
 assert y in (-4,4)
 # published sign polynomial equals +1 at zero
 return y<0
def SORT(x):
 v=[b(x,i) for i in range(4)]
 return v==sorted(v) or v==sorted(v,reverse=True)
def HOD(n,x):return x<(2*(1<<n))//3 # lex segment after coordinate complement, identical affine/influence data
def phi_floor(N):
 # floor(N*(sqrt(5)-1)/2), exact integer arithmetic
 return (isqrt(5*N*N)-N)//2
def hod_dual_finite(x,m,k):
 # lambda is the m-bit lex 2/3 truncation; k steps kappa_{k+1}=(lambda AND kappa_k)^dual.
 if k==0:return HOD(m,x)
 n=(k+1)*m;y=((1<<n)-1)^x
 return not (HOD(m,y&((1<<m)-1)) and hod_dual_finite(y>>m,m,k-1))

def hod_nand_phi(x,m,k):
 if k==0:return x<phi_floor(1<<m)
 p=m*(1<<(k-1))
 return not (hod_nand_phi(x&((1<<p)-1),m,k-1) and hod_nand_phi(x>>p,m,k-1))

def gpw_restricted(x):
 # 2x2 cells indexed (row,column) by 2*row+col. 3 bits/cell:
 # value bit, pointer row and non-null bit. Pointer target always opposite column.
 vals=[b(x,3*i) for i in range(4)];p=[(2*b(x,3*i+1)+(1-i%2)) if b(x,3*i+2) else None for i in range(4)]
 marked=[c for c in (0,1) if vals[c] and vals[c+2]]
 if len(marked)!=1:return False
 col=marked[0];a=[i for i in (col,col+2) if p[i] is not None]
 return len(a)==1 and vals[p[a[0]]]==0

def subcube_partition(n,S,order):
 # Recursively partition the target set using coordinates; uniform full nodes are leaves.
 A=list(points(S));out=[]
 def rec(X,depth):
  if not X:return
  if len(X)==1<<(n-depth):out.append(frozenset(X));return
  j=order[depth];a=[];b1=[]
  for x in X:(b1 if x>>j&1 else a).append(x)
  rec(a,depth+1);rec(b1,depth+1)
 rec(A,0)
 return out

def affine_merge(A):
 A=list(A)
 while True:
  D=defaultdict(list)
  for X in A:
   x=min(X);D[frozenset(v^x for v in X)].append(X)
  B=[];changed=False
  for L,G in D.items():
   G.sort(key=min)
   i=0
   while i+1<len(G):
    B.append(G[i]|G[i+1]);i+=2;changed=True
   if i<len(G):B.append(G[i])
  if not changed:return B
  A=B

def verify_partition(n,S,P):
 # Exact closure can be checked with a basis rather than quadratic all-pairs.
 seen=0;cost=0;Dmax=0;hist=Counter()
 for A in P:
  assert A;v=min(A);D={x^v for x in A};L={0}
  for a in sorted(D):
   if a not in L:L|={x^a for x in L}
  assert L==D
  d=len(D).bit_length()-1;c=n-d
  K=sum(1<<x for x in A);assert not seen&K;seen|=K
  cost+=len(A)*c;Dmax=max(Dmax,c);hist[c]+=1
 assert seen==S
 return cost,Dmax,tuple(sorted(hist.items()))

def special_partition(n,S,name):
 if name.startswith('IP') and n%2==0:
  m=n//2;N=1<<m
  P=[frozenset(x|(y<<m) for y in range(N) if parity(x&y)==1) for x in range(1,N)]
  assert S==sum(1<<x for A in P for x in A)
  return P
 if name.startswith('ADDR'):
  a=int(name[4:]);N=1<<n;P=[]
  for z in range(1<<a):
   A=frozenset(x for x in range(N) if (x&((1<<a)-1))==z and S>>x&1)
   P.append(A)
  return P
 return None

@lru_cache(maxsize=None)
def flats_cached(n):return allflats(n)
def exact_target_lower(n,S):
 F=flats_cached(n);d={x:-1 for x in points(S)}
 for A,r in F.items():
  if A&S==A:
   for x in points(A):d[x]=max(d[x],r)
 assert min(d.values(),default=0)>=0
 return sum(n-r for r in d.values()),max((n-r for r in d.values()),default=0)

@lru_cache(maxsize=None)
def flat_const_masks(n):
 return {A:tuple(a for a in range(1,1<<n) if const_on_flat(A,a)) for A in flats_cached(n)}

def targeted_freq_lower(n,W,T,name):
 N=1<<n;t=T.bit_count();active=[a for a in range(1,N) if W[a]]
 if n<=6:
  d={a:n+1 for a in active};AA=set(active)
  for A,r in flats_cached(n).items():
   if A&T==A:
    for a in flat_const_masks(n)[A]:
     if a in AA:d[a]=min(d[a],n-r)
 else:
  d={a:n-(((t+abs(W[a])//2)//2).bit_length()-1) for a in active}
 if name.startswith(('MAJ','IP')):
  d={a:max(x,n//2+1) for a,x in d.items()}
 assert all(1<=x<=n for x in d.values())
 return sum(W[a]*W[a]*x for a,x in d.items()),tuple(sorted(Counter(d.values()).items()))

def folding(W):
 S=[a for a,w in enumerate(W) if w]
 F=Counter(a^b for a,b in combinations(S,2))
 if F:assert min(F.values())>=2
 return tuple(sorted(Counter(F.values()).items()))

def exact_target_partition(n,T,cap,budget=150000):
 # Exact memoized target-only DP. If budget reached, return None, never claim an optimum.
 F=flats_cached(n);by={x:[] for x in points(T)}
 for A,d in F.items():
  if A&T==A and n-d<=cap:
   for x in points(A):by[x].append((A,(n-d)*A.bit_count()))
 if any(not a for a in by.values()):return 10**9,0,None
 for x in by:by[x].sort(key=lambda A:(-A[0].bit_count(),A[0]))
 lower={x:min(w//A.bit_count() for A,w in by[x]) for x in by}
 nodes=0;choice={}
 class Stop(Exception):pass
 @lru_cache(maxsize=None)
 def dp(S):
  nonlocal nodes
  nodes+=1
  if nodes>budget:raise Stop
  if not S:return 0
  lb=sum(lower[x] for x in points(S));x=next(points(S));best=10**9
  if cap==n:best=n*S.bit_count();choice[S]=None
  for A,w in by[x]:
   if A&S!=A:continue
   R=S^A
   if w+sum(lower[y] for y in points(R))>=best:continue
   val=w+dp(R)
   if val<best:best=val;choice[S]=A
   if best==lb:break
  return best
 try:
  val=dp(T);P=[]
  if val>=10**9:return val,nodes,None
  S=T
  while S:
   A=choice[S]
   if A is None:P.extend(frozenset([x]) for x in points(S));break
   P.append(frozenset(points(A)));S^=A
  assert verify_partition(n,T,P)[0]==val
  return val,nodes,P
 except Stop:return None,nodes,None

def diag(name,n,S):
 N=1<<n;W,B=walsh(n,S);sp=sum(bool(w) for w in W);w2=Counter(w*w for w in W if w)
 if not B: return print('TARGET',name,n,'constant','s',sp)
 gran=max((n-((abs(w)&-abs(w)).bit_length()-1) for w in W if w),default=0)
 # coefficient granularity lower on max codim: every Fourier coefficient of f = +/- (1-2 sum indicators)
 # denominator of any nonintegral coeff divides 2^(D-1).
 loD=gran+1 if sp>=2 else 1
 candidates=[];lower=[]
 for T in minority(n,S):
  low=T.bit_count()*(n-(T.bit_count().bit_length()-1));ld=loD
  if n<=6:
   a,c=exact_target_lower(n,T);low=max(low,a);ld=max(ld,c)
  if name.startswith('MAJ'):
   low=max(low,T.bit_count()*(n//2+1));ld=max(ld,n//2+1)
  if name.startswith('IP') and n%2==0:
   low=max(low,T.bit_count()*(n//2+1));ld=max(ld,n//2+1)
  lower.append((low,ld))
  P=special_partition(n,T,name)
  if P is not None:candidates.append(verify_partition(n,T,P))
  for order in [tuple(range(n)),tuple(reversed(range(n))),tuple(range(0,n,2))+tuple(range(1,n,2))]:
   P=subcube_partition(n,T,order)
   candidates.append(verify_partition(n,T,P));candidates.append(verify_partition(n,T,affine_merge(P)))
  # Affine merges of singleton partition, another deterministic legal cover.
  candidates.append(verify_partition(n,T,affine_merge([frozenset([x]) for x in points(T)])))
 low=min(a for a,b in lower);ld=min(b for a,b in lower)
 upper=min(candidates);cap=min(candidates,key=lambda a:(a[1],a[0]))
 assert upper[0]>=low and cap[1]>=ld
 if n<=6 and name in {'MAJ','Kushilevitz_HI','SORT','ADDR2','IP'}:
  opt=[]
  for T in minority(n,S):
   out,nodes,P=exact_target_partition(n,T,n)
   print('TARGET_OPT',name,n,'fiber',T,'cost',out,'states',nodes,'partition_masks',tuple(sum(1<<x for x in A) for A in P) if P is not None else None,flush=True)
   if out is not None:
    assert out>=low
    opt.append(out)
    if P is not None:candidates.append(verify_partition(n,T,P))
  if len(opt)==len(minority(n,S)):low=min(opt)
  upper=min(candidates);cap=min(candidates,key=lambda a:(a[1],a[0]))
  assert upper[0]>=low and cap[1]>=ld
 H=2*n-sum(z*k*log2(z) for z,k in w2.items())/(N*N)
 flo,fh=min(targeted_freq_lower(n,W,T,name) for T in minority(n,S))
 fup=n*(N*N-W[0]*W[0]);ib=2*B*N;ibmin=min_basis_influence_num(n,W)
 assert flo<=fup and 0<ibmin<=ib and (sp-int(bool(W[0])))<=N
 # Reuse one minority singleton for every nonzero active frequency: exact load count/N <=1.
 print('FREQ_TARGET',name,n,'lower_over_I',Fraction(flo,ib),'singleton_upper_over_I',Fraction(fup,ib),'lower_over_min_basis_I',Fraction(flo,ibmin),'singleton_upper_over_min_basis_I',Fraction(fup,ibmin),'min_d_hist' if n<=6 else 'certified_lower_d_hist',fh,'singleton_load',Fraction(sp-int(bool(W[0])),N),'fold_hist' if sp<=512 else 'fold_hist_skipped',folding(W) if sp<=512 else (),flush=True)
 # retain exact Walsh histogram via abs coefficients; decimal entropy only annotation.
 print('TARGET',name,n,'minority',min(S.bit_count(),N-S.bit_count()),'s',sp,'Inf',str(Fraction(2*B,N)),'cost_num_interval',low,upper[0],'cap_interval',ld,cap[1],'mean_upper_cap',upper[1],'cap_upper_cost_num',cap[0],'mean_over_I_interval',str(Fraction(low,2*B)),str(Fraction(upper[0],2*B)),'H_over_I_decimal',round(H/(2*B/N),8),'Walsh_abs_hist',tuple(sorted(Counter(abs(w) for w in W if w).items())),'mean_partition',upper[2],flush=True)

def targets():
 for n in range(5,13):
  diag('CONSTANT',n,0)
  diag('AND',n,mask(n,lambda x:andn(n,x)))
  diag('OR',n,mask(n,lambda x:orn(n,x)))
  diag('PARITY',n,mask(n,parity))
  diag('single_flip_parity',n,mask(n,parity)^1)
  diag('single_flip_constant',n,1)
  diag('MAJ',n,mask(n,lambda x:majority(n,x)))
  diag('HOD_2/3',n,mask(n,lambda x:HOD(n,x)))
  diag('HOD_phi',n,mask(n,lambda x:x<phi_floor(1<<n)))
  diag('sparseflip_constant3',n,(1<<0)|(1<<1)|(1<<3))
  diag('sparseflip_parity3',n,mask(n,parity)^((1<<0)|(1<<1)|(1<<3)))
  diag('padded_AND3',n,mask(n,lambda x:andn(3,x&7)))
  if n%2==0:
   diag('IP',n,mask(n,lambda x:IP(n//2,x)))
   diag('single_flip_bent',n,mask(n,lambda x:IP(n//2,x))^1)
   diag('bent_flip3',n,mask(n,lambda x:IP(n//2,x))^((1<<0)|(1<<1)|(1<<3)))
  if n in (6,8,10,12):
   diag('AND_of_OR2',n,mask(n,lambda x:all(y!=0 for y in block(n//2,2,x))))
   diag('OR_of_AND2',n,mask(n,lambda x:tribes(n//2,2,x)))
   diag('XOR_of_AND2',n,mask(n,lambda x:sum(andn(2,y) for y in block(n//2,2,x))%2))
   diag('AND_of_PARITY2',n,mask(n,lambda x:all(parity(y) for y in block(n//2,2,x))))
   diag('OR_of_PARITY2',n,mask(n,lambda x:any(parity(y) for y in block(n//2,2,x))))
  if n in (6,9,12):
   diag('Tribes_width3',n,mask(n,lambda x:tribes(n//3,3,x)))
   diag('XOR_of_MAJ3',n,mask(n,lambda x:sum(majority(3,y) for y in block(n//3,3,x))%2))
  if n in (6,11): # a=2 yields 6 bits, a=3 yields11 bits
   a=2 if n==6 else 3;diag('ADDR'+str(a),n,mask(n,lambda x:addr(a,x)))
 # exact finite published HI gadget and its AND2 lift (not full recursive 36-bit iterate)
 assert not HI(0) and all(HI(1<<i) for i in range(6))
 diag('Kushilevitz_HI',6,mask(6,HI))
 diag('HI_AND2',12,mask(12,lambda x:compose(HI,lambda y:andn(2,y),6,2,x)))
 diag('HI_OR2',12,mask(12,lambda x:compose(HI,lambda y:orn(2,y),6,2,x)))
 diag('HI_XOR2',12,mask(12,lambda x:compose(HI,parity,6,2,x)))
 diag('SORT',4,mask(4,SORT))
 diag('SORT_AND2',8,mask(8,lambda x:compose(SORT,lambda y:andn(2,y),4,2,x)))
 diag('SORT_XOR2',8,mask(8,lambda x:compose(SORT,parity,4,2,x)))
 diag('SORT_OR3',12,mask(12,lambda x:compose(SORT,lambda y:orn(3,y),4,3,x)))
 # Genuine recursive read-once 2x2 block tribes as 4-variable outer on 4 inner groups (16 full bits); use 3 outer blocks width 2 each, inner width2 (12 bits).
 diag('iterated_tribes_w2_t3_restricted',12,mask(12,lambda x:compose(lambda y:tribes(3,2,y),lambda y:andn(2,y),6,2,x)))
 diag('iterated_tribes_OR2_substitution',12,mask(12,lambda x:compose(lambda y:tribes(3,2,y),lambda y:orn(2,y),6,2,x)))
 diag('HOD_2/3_AND_OR2',12,mask(12,lambda x:HOD(10,x&1023) and orn(2,x>>10)))
 diag('HOD_phi_AND_OR2',12,mask(12,lambda x:(x&1023)<phi_floor(1024) and orn(2,x>>10)))
 # Actual depth-two tribes (4^2=16 bits) restricted by fixing the fourth inner block all-one.
 diag('iterated_Tribes_2x2_one_inner_block_pinned',12,mask(12,lambda x:(tribes(2,2,x&15) and tribes(2,2,(x>>4)&15)) or tribes(2,2,x>>8)))
 for n in (5,7,9,11):
  S=mask(n,lambda x:HOD(n-2,x&((1<<(n-2))-1)) and orn(2,x>>(n-2)))
  assert S.bit_count()==(1<<(n-1))-1
  S|=1<<next(x for x in range(1<<n) if not S>>x&1)
  diag('HOD_2/3_balanced_one_flip',n,S)
 for k in (1,2,3):
  n=3*(k+1);diag('HOD_dual_kappa3_step'+str(k),n,mask(n,lambda x:hod_dual_finite(x,3,k)))
 for m,k in ((3,1),(4,1),(3,2)):
  n=m*(1<<k);diag('HOD_NAND_phi_'+str(m)+'_'+str(k),n,mask(n,lambda x:hod_nand_phi(x,m,k)))
 diag('GPW_2x2_restricted_pointer',12,mask(12,gpw_restricted))
 for n in [9,11,21,101]:
  m=n//2;I=Fraction(n*comb(n-1,m),1<<(n-1));print('MAJ_ANALYTIC',n,'partition_ratio_lower',Fraction(m+1,2)/I,'freq_ratio_lower',Fraction(m+1,1)/I,flush=True)
 # Large-n exact lower bound follows same finite formula; verify rational inequality without giant log.
 n=1001;m=n//2;I=Fraction(n*comb(n-1,m),1<<(n-1));assert Fraction(m+1,1)>19*I;print('MAJ_ANALYTIC',n,'freq_ratio_lower_gt_19',True)
 print('PASS')
if __name__=='__main__':
 exhaust_small();targets()
```
