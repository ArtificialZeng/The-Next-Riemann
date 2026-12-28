from itertools import combinations,product
from random import Random
from functools import lru_cache

def rank(xs):
 piv={}
 for v in xs:
  while v:
   j=v.bit_length()-1
   if j not in piv:piv[j]=v;break
   v^=piv[j]
 return len(piv)
@lru_cache(None)
def patterns(k,r):
 rows=[a for a in product(range(r+1),repeat=k) if sum(a)==r]
 def go(rem,q):
  if len(q)==k:
   if tuple(zip(*q))==tuple(sorted(zip(*q))):yield tuple(sorted(zip(*q)))
   return
  for a in rows:
   if all(x<=y for x,y in zip(a,rem)):yield from go(tuple(y-x for x,y in zip(a,rem)),q+[a])
 return tuple(go((r,)*k,[]))
def verify_family(k,r,indep):
 rowm=[((1<<r)-1)<<(i*r) for i in range(k)];groups={}
 for s in combinations(range(k*r),r):
  if not indep(s):continue
  m=sum(1<<i for i in s);c=tuple((m&x).bit_count() for x in rowm);groups.setdefault(c,[]).append(m)
 for q in patterns(k,r):
  L=[groups.get(c,[]) for c in q];L.sort(key=len)
  def choose(i,mask):
   if i==k:return True
   return any(choose(i+1,mask|m) for m in L[i] if not mask&m)
  assert choose(0,0),(k,r,q)
 return len(patterns(k,r))
def run():
 rng=Random(55);n=0
 for k in range(2,6):
  pairs=list(combinations(range(3),2))
  for p in product(pairs,repeat=k-1):
   v=(0,1)+sum(p,())
   n+=verify_family(k,2,lambda s:v[s[0]]!=v[s[1]])
 allb=[b for b in combinations(range(1,8),3) if rank(b)==3]
 for b,c in product(allb,repeat=2):
  v=(1,2,4)+b+c;n+=verify_family(3,3,lambda s:rank(v[i]for i in s)==3)
 for k,r,trials in [(4,3,50),(3,4,100),(4,4,50)]:
  for _ in range(trials):
   v=[1<<i for i in range(r)]
   for j in range(1,k):
    while True:
     row=[rng.randrange(1,1<<r)for i in range(r)]
     if rank(row)==r:break
    v+=row
   n+=verify_family(k,r,lambda s:rank(v[i]for i in s)==r)
 for k,r,trials in [(3,3,30),(4,3,30),(3,4,30),(4,4,30)]:
  allrows={((1<<r)-1)<<(i*r)for i in range(k)}
  cand=[sum(1<<i for i in s)for s in combinations(range(k*r),r)];cand=[m for m in cand if m not in allrows]
  for _ in range(trials):
   rng.shuffle(cand);bad=set()
   for m in cand:
    if all((m&x).bit_count()<=r-2 for x in bad):bad.add(m)
   n+=verify_family(k,r,lambda s:sum(1<<i for i in s) not in bad)
 return n
if __name__=='__main__':print(run())
