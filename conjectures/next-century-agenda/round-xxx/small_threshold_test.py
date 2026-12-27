#!/usr/bin/env python3
"""Exhaustive PGL2-normalized native parity-collapse search in F64."""
from itertools import combinations, permutations
from finite_field_audit import GF
q=64;F=GF(6);full=(1<<(q+1))-1
# One column for each field coordinate of each possible residue, with all undefined
# values set to zero temporarily. The excluded-point mask enforces the actual domain.
vectors={}
for a in range(q+1):
    vs=[]
    for j in range(6):
        w=0
        for x in range(q+1):
            if x==a:continue
            u=0 if x==q else x if a==q else F.inv[x^a]
            w|=F.tr[F.mul(1<<j,u)]<<x
        vs.append(w)
    vectors[a]=vs
def search(h):
    total=nonnull=found=0;dims={};good=[]
    example=None
    for extra in combinations(range(2,q),h-3):
        A=(0,1,q)+extra;mask=full
        for a in A:mask^=1<<a
        cols=[mask]+[v&mask for a in A for v in vectors[a]]
        piv={};ker=[]
        for i,v in enumerate(cols):
            k=1<<i
            while v:
                b=v.bit_length()-1
                if b not in piv:piv[b]=(v,k);break
                u,w=piv[b];v^=u;k^=w
            if not v:ker.append(k)
        total+=1;dims[len(ker)]=dims.get(len(ker),0)+1
        if not ker:continue
        nonnull+=1
        # A nonzero kernel vector with all h residues nonzero collapses exactly
        # on its own domain. No implicit assumptions about zero-residue cases.
        for r in range(1,1<<len(ker)):
            z=0
            for j,u in enumerate(ker):
                if r>>j&1:z^=u
            res=[(z>>(1+6*j))&63 for j in range(h)]
            if all(res):
                found+=1;good.append(tuple(sorted(A)))
                if example is None:example=[A,res,z&1]
                break
    return {'h':h,'sets':total,'nontrivial_kernels':nonnull,'nullities':dims,'full_support_examples':found,'example':example,'good_sets':good}
def normalized_orbit(A):
    def xy(x):return (1,0) if x==q else (x,1)
    def det(x,y):
        a,b=xy(x);c,d=xy(y)
        return F.mul(a,d)^F.mul(b,c)
    ans=set()
    for u,v,w in permutations(A,3):
        norm=[]
        for x in A:
            den=F.mul(det(x,w),det(v,u));num=F.mul(det(x,u),det(v,w))
            y=q if not den else F.mul(num,F.inv[den])
            norm.append(y)
        ans.add(tuple(sorted(norm)))
    return ans
def run():
    a,b=search(5),search(6)
    assert a['nontrivial_kernels']==0 and a['sets']==1891
    assert b['sets']==37820 and b['full_support_examples']==60
    # Three projective orbits, one orbit after adjoining Frobenius.
    A,res,const=b['example'];orb=normalized_orbit(A)
    allsets=set(b['good_sets']);assert orb<=allsets
    rest=set(b['good_sets']);orbits=[]
    while rest:
        C=min(rest);o=normalized_orbit(C);assert o<=rest
        orbits.append((C,len(o)));rest-=o
    assert sorted(v for _,v in orbits)==[20,20,20]
    conjugates=set()
    for j in range(6):
        A_j=tuple(q if x==q else F.exp[(F.log[x]*(1<<j))%(q-1)] if x else 0 for x in A)
        conjugates|=normalized_orbit(A_j)
    assert conjugates==allsets
    print('normalized orbit sizes',orbits,flush=True)
    for x in range(q+1):
        if x in A:continue
        z=0
        for pole,c in zip(A,res):
            u=0 if x==q else x if pole==q else F.inv[x^pole]
            z^=F.mul(c,u)
        assert F.tr[z]==const
    print("F64 normalized sets: h=5",a['sets'],"zero nullities; h=6",b['sets'],"with",b['full_support_examples'],"full-support collapses, three PGL2 orbits forming one semilinear orbit.")
    print("F64 modulus",F.mod,"exact witness",b['example'])
    return a['sets']+b['sets']+q+1-6+5
if __name__=='__main__':run()
