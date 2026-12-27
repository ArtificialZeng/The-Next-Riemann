#!/usr/bin/env python3
"""Exact CFDA finite fields, signed Walsh sums, nonlinear tests, and residue kernels."""
import argparse,json,math,random,itertools
from collections import Counter
class GF:
    def __init__(self,d):
        self.d=d;self.q=q=1<<d
        for mod in range(q+1,2*q,2):
            seq=[];x=1
            for i in range(q-1):
                seq.append(x);x<<=1
                if x&q:x^=mod
                if x==1:break
            if len(seq)==q-1 and x==1:break
        else:raise ValueError(d)
        self.mod=mod;self.exp=seq+seq;self.log=[-1]*q
        for i,x in enumerate(seq):self.log[x]=i
        self.inv=[0]+[self.exp[q-1-self.log[x]] for x in range(1,q)]
        self.tr=[]
        for x in range(q):
            z=x;t=x
            for _ in range(d-1):z=self.mul(z,z);t^=z
            assert t in (0,1);self.tr.append(t)
    def mul(self,a,b):return self.exp[self.log[a]+self.log[b]] if a and b else 0
    def sq(self,x):return self.mul(x,x)

def words(F,poles,res):
    q=F.q;A=set(poles);out=[];xs=[]
    for x in range(q+1):
        if x in A:continue
        v=0
        for i,(a,c) in enumerate(zip(poles,res)):
            f=0 if x==q else F.mul(c,x if a==q else F.inv[x^a])
            v|=F.tr[f]<<i
        out.append(v);xs.append(x)
    return xs,out

def fwht(a):
    a=list(a);h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):x,y=a[j],a[j+h];a[j]=x+y;a[j+h]=x-y
        h*=2
    return a

def bitcols(values,N):
    cols=[bytearray((len(values)+7)//8) for _ in range(N)]
    for j,x in enumerate(values):
        while x:
            bit=x&-x;i=bit.bit_length()-1
            cols[i][j//8]|=1<<(j%8);x^=bit
    return [int.from_bytes(x,'little') for x in cols]

def rank(vs):
    piv={}
    for v in vs:
        while v:
            k=v.bit_length()-1
            if k in piv:v^=piv[k]
            else:piv[k]=v;break
    return len(piv)

def nonlinear(cols1,cols2,Q,M,N,seed):
    rng=random.Random(seed);out={}
    for deg in (2,3):
        mons=list(itertools.combinations(range(N),deg)); terms=[]
        for inds in mons:
            a,b=cols1[inds[0]],cols2[inds[0]]
            for j in inds[1:]:a&=cols1[j];b&=cols2[j]
            terms.append((a,b))
        best=None;bestval=-1
        for t in range(64):
            # 32 sparse/32 dense; include selected disjoint quadratic or cubic phase.
            if t==0: pick=[i for i,v in enumerate(mons) if v[0]%deg==0 and tuple(range(v[0],v[0]+deg))==v]
            else:pick=rng.sample(range(len(mons)),min(len(mons),rng.randrange(1,2*N) if t<32 else max(1,len(mons)//2)))
            a=b=0
            for i in pick:u,v=terms[i];a^=u;b^=v
            u,v=a.bit_count(),b.bit_count();delta=abs(u*M-v*Q)
            if delta>bestval:bestval=delta;best={'accepted_source':u,'accepted_uniform':v,'numerator':delta,'denominator':Q*M,'terms':[mons[i] for i in pick]}
        out[str(deg)]=best
    return out

def audit_config(F,name,poles,res,seed):
    N=len(poles);Q=F.q+1-N;M=1<<N
    xs,w=words(F,poles,res);assert len(w)==Q
    c=Counter(w);counts=[c.get(i,0) for i in range(M)];W=fwht(counts)
    assert W[0]==Q and sum(v*v for v in W)==M*sum(v*v for v in counts)
    best={};checks=2
    for s,v in enumerate(W[1:],1):
        h=s.bit_count();excess=max(0,abs(v)-(N-h))
        assert excess*excess<=4*(h-1)**2*F.q;checks+=1
        if h not in best or abs(v)>abs(best[h][1]):best[h]=[s,v]
    C1=bitcols(w,N);C2=bitcols(range(M),N)
    # Independent direct parity checks for all coordinate pairs and selected triples.
    for h in (1,2,3):
        for inds in itertools.combinations(range(N),h):
            b=s=0
            for j in inds:b^=C1[j];s|=1<<j
            assert W[s]==Q-2*b.bit_count();checks+=1
    nr=nonlinear(C1,C2,Q,M,N,seed);checks+=128
    rm_rank={}
    for r in (1,2,3):
        cols=[(1<<Q)-1]
        for h in range(1,r+1):
            for inds in itertools.combinations(range(N),h):
                v=C1[inds[0]]
                for j in inds[1:]:v&=C1[j]
                cols.append(v)
        rk=rank(cols);rm_rank[str(r)]=[len(cols),rk];checks+=1
    return {'field_modulus':F.mod,'name':name,'N':N,'Q':Q,'poles':poles,'residues':res,'support_size':len(c),'collision_pairs':sum(a*a for a in counts),'max_signed_W_by_weight':best,'max_abs_W':max(abs(v) for v in W[1:]),'TV_numerator':sum(abs(v*M-Q) for v in counts),'TV_denominator':2*Q*M,'nonlinear_tests':nr,'RM_evaluation_ranks':rm_rank,'checks':checks}

def kernel(F,poles):
    # Columns for constant bit and all coefficient bits of residues. Kernel iff
    # some (possibly zero coefficients) linear-combination parity is constant.
    xs=[x for x in range(F.q+1) if x not in set(poles)];n=len(xs)
    vs=[(1<<n)-1]
    for a in poles:
        vals=[]
        for x in xs:
            u=0 if x==F.q else x if a==F.q else F.inv[x^a]
            v=0
            for i in range(F.d):v|=F.tr[F.mul(1<<i,u)]<<i
            vals.append(v)
        vs+=bitcols(vals,F.d)
    rk=rank(vs)
    return {'field_degree':F.d,'poles':poles,'points':n,'columns':len(vs),'rank':rk,'nullity':len(vs)-rk}

def subfield_kernel_exhaustive(F,H):
    d=F.d;s=len(H);xs=[x for x in range(F.q) if x not in set(H)]
    cols=[];evs=[]
    for a in H:
        vals=[]
        for x in xs:
            u=F.inv[x^a];v=sum(F.tr[F.mul(1<<i,u)]<<i for i in range(d));vals.append(v)
        cols+=bitcols(vals,d)
        for i in range(d):evs.append(sum(F.tr[F.mul(1<<i,F.inv[x^a])]<<j for j,x in enumerate(H) if x!=a))
    piv={};basis=[]
    for i,v in enumerate(cols):
        z=1<<i
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=(v,z);break
            u,w=piv[k];v^=u;z^=w
        if not v:
            ev=0
            for j,e in enumerate(evs):
                if z>>j&1:ev^=e
            basis.append((z,ev))
    assert len(basis)==3*(d//2)-1
    z=ev=0;best=s+1;valid=0;bestres=None;hist=Counter()
    for t in range(1,1<<len(basis)):
        i=(t&-t).bit_length()-1;v,w=basis[i];z^=v;ev^=w
        res=[(z>>(j*d))&(F.q-1) for j in range(s)]
        sup=sum(bool(c)<<j for j,c in enumerate(res))
        assert ev&~sup==0 # exact parity also on every newly unpunctured point
        valid+=1;h=sup.bit_count();hist[h]+=1
        if h<best:best=h;bestres=res
    assert best==s-1
    return {'d':d,'subfield_size':s,'kernel_dimension':len(basis),'nonzero_native_collapse_vectors':valid,'minimum_support':best,'support_histogram':dict(hist),'poles':H,'example_residues':bestres,'checks':valid+2}

def run():
    rows=[];kern=[];qsub=[];exhaustive=[]
    for d in range(12,17):
        F=GF(d);q=F.q;N={12:11,13:12,14:13,15:14,16:16}[d];rng=random.Random(90210+d)
        p=rng.sample(range(q),N-1)+[q];r=[rng.randrange(1,q) for _ in p]
        rows.append(audit_config(F,'generic+infinity',p,r,d))
        rows.append(audit_config(F,'binary',list(range(N)),[1]*N,d+50))
        n=1<<(N.bit_length()-1)
        rows.append(audit_config(F,'additive-subspace',list(range(n)),[1]*n,d+100))
        a=2; c=rng.randrange(1,q);ps=[];rs=[]
        for _ in range(min(N,d)):ps.append(a);rs.append(c);a=F.sq(a);c=F.sq(c)
        assert len(set(ps))==len(ps)
        rows.append(audit_config(F,'Frobenius-orbit',ps,rs,d+150))
        print(d,'completed',flush=True)
    for d in range(2,13):
        F=GF(d);q=F.q
        h=min(1<<(d//2),64)
        for k in sorted(set([1,2,max(1,h//2),min(h,q-1)])):
            kern.append(kernel(F,list(range(k))))
        if d%2==0:
            s=1<<(d//2);H=[x for x in range(q) if x==0 or F.log[x]%(s+1)==0]
            assert len(H)==s
            xs,w=words(F,H,[1]*s)
            assert all(v.bit_count()%2==0 for v in w)
            assert len(xs)==q+1-s
            qsub.append({'d':d,'h':s,'Q':len(xs),'full_parity_sum':len(xs),'point_count':2*q+2-s,'checks':len(xs)+2})
            kern.append(kernel(F,H));kern.append(kernel(F,H[:-1]))
            if d>=4:exhaustive.append(subfield_kernel_exhaustive(F,H))
    return {'configurations':rows,'residue_kernel_search':kern,'quadratic_subfield':qsub,'subfield_kernel_exhaustive':exhaustive,'checks':sum(r['checks'] for r in rows+qsub+exhaustive)+len(kern)}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',default='finite_field_audit.json');a=p.parse_args()
    data=run()
    with open(a.output,'w') as f:json.dump(data,f,separators=(',',':'));f.write('\n')
    print('checks',data['checks'],'configs',len(data['configurations']),'kernels',len(data['residue_kernel_search']))
