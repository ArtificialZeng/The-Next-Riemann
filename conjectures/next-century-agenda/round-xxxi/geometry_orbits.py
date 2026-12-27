#!/usr/bin/env python3
"""Exact dihedral pole-divisor kernels, F64 orbit models and larger-field audit."""
import argparse,json,math,itertools
class GF:
    def __init__(self,d):
        self.d=d;self.q=q=1<<d
        for mod in range(q+1,2*q,2):
            seq=[];x=1
            for _ in range(q-1):
                seq.append(x);x<<=1
                if x&q:x^=mod
                if x==1:break
            if len(seq)==q-1 and x==1:break
        self.mod=mod;self.exp=seq+seq;self.log=[-1]*q
        for i,x in enumerate(seq):self.log[x]=i
        self.inv=[0]+[self.exp[q-1-self.log[x]] for x in range(1,q)]
        self.tr=[]
        for x in range(q):
            z=t=x
            for _ in range(d-1):z=self.mul(z,z);t^=z
            assert t in (0,1);self.tr.append(t)
    def mul(self,a,b):return self.exp[self.log[a]+self.log[b]] if a and b else 0
    def pow(self,a,m):return self.exp[(self.log[a]*m)%(self.q-1)] if a else int(m==0)

def kernel(cols):
    piv={};out=[]
    for i,v in enumerate(cols):
        z=1<<i
        while v:
            b=v.bit_length()-1
            if b not in piv:piv[b]=(v,z);break
            u,w=piv[b];v^=u;z^=w
        if not v:out.append(z)
    return out

def trace_columns(F):
    # Base inverse-trace columns indexed by x. Translate x -> x xor a by
    # swapping blocks of 2^i packed bits (exact bit permutation).
    q=F.q;full=(1<<q)-1
    base=[sum(F.tr[F.mul(1<<j,F.inv[x])]<<x for x in range(q)) for j in range(F.d)]
    masks=[sum(((1<<(1<<i))-1) << k for k in range(0,q,2<<i)) for i in range(F.d)]
    cols=[base]
    for a in range(1,q):
        z=a&-a;i=z.bit_length()-1;m=masks[i]
        cols.append([((v&m)<<z)|((v&(full^m))>>z) for v in cols[a^z]])
    return cols

def J(F,x,r):return F.pow(x,r)^F.pow(x,-r)

def scan(F,r,cols):
    q=F.q;full=(1<<q)-1
    fibres={}
    for x in range(1,q):fibres.setdefault(J(F,x,r),[]).append(x)
    assert len(fibres[0])==r
    assert all(len(A)==2*r for t,A in fibres.items() if t)
    params=[];ks={};checks=q-1
    for t,A in sorted(fibres.items()):
        if not t:continue
        mask=full^sum(1<<x for x in A)
        # Infinity is unpunctured and all marks vanish there, so parity must be 0.
        ker=kernel([v&mask for a in A for v in cols[a]])
        ks[len(ker)]=ks.get(len(ker),0)+1;checks+=1
        # Invariant rational functions c/(J+t) form a distinguished subspace.
        js=[v for v in fibres if v!=t]
        invker=kernel([sum(F.tr[F.mul(1<<j,F.inv[v^t])]<<i for i,v in enumerate(js)) for j in range(F.d)])
        checks+=1
        if ker or invker:
            row={'t':t,'poles':A,'kernel_dimension':len(ker),'invariant_kernel_basis':invker,'full_support_witnesses':[]}
            if len(ker)<=22:
                z=0
                for k in range(1,1<<len(ker)):
                    z^=ker[(k&-k).bit_length()-1]
                    c=[(z>>(F.d*j))&(q-1) for j in range(len(A))]
                    if all(c):
                        for x in range(q):
                            if x in A:continue
                            v=0
                            for a,b in zip(A,c):v^=F.mul(b,F.inv[x^a])
                            assert F.tr[v]==0;checks+=1
                        row['full_support_witnesses'].append(c)
            for c in invker:
                # J'(a)=a^(r-1)+a^(-r-1)=t/a, so actual residue is ca/t.
                weights=[F.mul(F.mul(c,a),F.inv[t]) for a in A]
                assert all(weights)
                for x in range(q):
                    if x in A:continue
                    v=0
                    for a,b in zip(A,weights):v^=F.mul(b,F.inv[x^a])
                    # Both rational functions vanish at 0? residue sum equals value zero at 0 for t !=0.
                    jx=0 if x==0 else F.mul(c,F.inv[J(F,x,r)^t])
                    assert v==jx;assert F.tr[v]==0;checks+=2
            params.append(row)
    return {'degree':F.d,'q':q,'r':r,'pole_count':2*r,'regular_orbits':len(fibres)-1,'kernel_dimension_histogram':ks,'exceptional_orbits':params,'checks':checks}

def run():
    rows=[]
    for d in (6,8,10,12):
        F=GF(d);s=1<<(d//2);cols=trace_columns(F);rng=[r for r in range(3,s//2) if (F.q-1)%r==0]
        for r in rng:
            z=scan(F,r,cols);rows.append(z);print(d,r,z['kernel_dimension_histogram'],flush=True)
    assert [(z['degree'],z['r']) for z in rows if z['exceptional_orbits']]==[(6,3)]
    z=rows[0];assert z['degree']==6 and z['r']==3
    assert [(r['t'],r['kernel_dimension'],r['invariant_kernel_basis']) for r in z['exceptional_orbits']]==[(15,1,[15]),(22,1,[22]),(24,1,[24])]
    F=GF(6)
    for t in (15,22,24):assert F.pow(t,3)^F.pow(t,2)^1==0
    return {'scans':rows,'checks':sum(z['checks'] for z in rows)+4}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',default='geometry_orbits.json');args=p.parse_args();D=run()
    with open(args.output,'w') as f:json.dump(D,f,indent=2)
    print('checks',D['checks'],'rows',len(D['scans']))
