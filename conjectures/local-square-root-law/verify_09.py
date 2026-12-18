"""Local spectral comparison. Run python3 -B verify_09.py in any directory.
Integer identities are exact. SVD output is diagnostic, not a proof.
"""
import math
from itertools import combinations, product, islice
from pathlib import Path
from random import Random
import numpy as np
import csv

OUT=Path(__file__).resolve().parent
def matrices(p):
    eta=np.zeros(p,dtype=np.int64)
    eta[1:]=-1
    eta[np.arange(1,p)**2%p]=1
    x=np.arange(p)[:,None]
    y=x.T
    P=eta[(x-y)%p]
    K=eta[(x**3+(x+1)*y)%p]
    F=np.exp((2j*math.pi/p)*(x*y%p))
    assert np.array_equal(P@P.T,p*np.eye(p,dtype=int)-1)
    I=[-i**3*pow(i+1,-1,p)%p for i in range(p-1)]
    assert max(I.count(i) for i in set(I))<=3
    assert np.array_equal(K[:-1],eta[(-1-x[:-1])%p]*P[I])
    assert np.all(K[-1]==eta[-1])
    assert np.all(np.sum(K==0,axis=0)<=3)
    assert np.all(np.sum(K==0,axis=1)<=1)
    # Not claimed to lack a more general hidden pullback.
    B=eta[(x**2+x*y+y**3+1)%p]
    assert np.all(np.sum(B==0,axis=1)<=3)
    assert np.all(np.sum(B==0,axis=0)<=2)
    return [('Fourier',F),('Paley',P),('cubic',K),('mixed',B)]

def blocks(p,m,mode):
    if mode=='all':
        pairs=combinations(range(p),m)
        yield from product(pairs,repeat=2)
    elif mode=='interval':
        yield (tuple(range(m)),)*2
    else:
        gen=Random(83009+p*10000+m)
        for _ in range(4096):
            yield tuple(tuple(sorted(gen.sample(range(p),m))) for _ in range(2))

def run(p,m,mode):
    mats=matrices(p)
    it=iter(blocks(p,m,mode))
    store={k:[] for k,_ in mats}
    indices=[]
    while True:
        z=list(islice(it,1024))
        if not z:break
        indices+=z
        i,j=np.array(z,dtype=int).transpose(1,0,2)
        for k,H in mats:
            V=H[i[:,:,None],j[:,None,:]]
            v=np.linalg.svd(V,compute_uv=False)
            assert np.allclose((v*v).sum(axis=1),(abs(V)**2).sum(axis=(1,2)))
            store[k].append(v)
    n=len(indices)
    if mode=='all':assert n==math.comb(p,m)**2
    for k,_ in mats:
        s=np.vstack(store[k])
        assert np.all(s[:,0]>0)
        sr=((s/s[:,0,None])**2).sum(axis=1)
        idx=int(np.flatnonzero(sr<=sr.min()+1.e-10)[0])
        a,b=indices[idx]
        fmt=lambda r:' '.join(f'{abs(t):.6f}' for t in r)
        yield dict(p=p,m=m,mode=mode,samples=n,matrix=k,
                   min_sr=f'{sr.min():.6f}',median_sr=f'{np.median(sr):.6f}',
                   max_op_over_root_m=f'{s[:,0].max()/math.sqrt(m):.6f}',
                   rows=' '.join(map(str,a)),cols=' '.join(map(str,b)),
                   near_min_singular_values=fmt(s[idx]),
                   median_singular_values=fmt(np.median(s,axis=0)))
def main():
    rows=[]
    for p,m in [(7,3),(7,4),(11,4),(13,3),(101,10),(251,15),(1009,31)]:
        for mode in (('all','interval') if p<=13 else ('sample','interval')):
            group=list(run(p,m,mode))
            rows+=group
            print(p,m,mode,group[0]['samples'],' '.join(t['matrix']+':'+t['min_sr'] for t in group))
    with (OUT/'spectral_09.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
if __name__=='__main__':
    main()
