from run import root,spec,out
from itertools import combinations,permutations
import numpy as np
import sys
def read(n,r,seed):
    a=np.loadtxt(out/f'trials{n}.csv',delimiter=',',skiprows=1)
    assert a.shape==(r*28,16) and np.all(a[:,0]==n) and np.all(a[:,2]==seed)
    assert np.array_equal(a[:,1],np.repeat(np.arange(r),28))
    assert np.array_equal(a[:,3:5],np.tile(list(combinations(range(8),2)),(r,1)))
    assert np.all(np.isfinite(a)) and np.all(a[:,8]>0) and np.all(a[:,8]<=a[:,5])
    print('N',n,'trials',r,'censored pairs',np.count_nonzero(a[:,7]<=0))
    assert np.all(a[:,5:8]>0) and np.all(np.diff(a[:,5:8],axis=1)>0)
    assert float((out/f'trials{n}.log').read_text().split()[-1])<1.e-10
    t=np.zeros((r,8,8,3))
    i,j=a[:,3:5].T.astype(int)
    t[a[:,1].astype(int),i,j,:]=t[a[:,1].astype(int),j,i,:]=a[:,5:8]
    return t

def score(t,rate):
    y=np.exp(-rate*t)
    h=lambda i,j,b:y[:,2*i+b,2*j+b]
    v=lambda i:y[:,2*i,2*i+1]
    x=lambda i,j:y[:,2*i,2*j+1]
    c=list(combinations(range(4),2))
    o=list(permutations(range(4),2))
    pairs={}
    pairs['context']=[(h(i,j,0),h(i,j,1)) for i,j in c]+[(v(i),v(j)) for i,j in c]
    pairs['compose']=[(x(i,j),h(i,j,0)+v(j)) for i,j in o]
    pairs['distant']=[(x(i,j),h(i,j,1)+v(k)) for i,j in o for k in range(4) if k not in (i,j)]
    pairs['choice']=[]
    for b in (0,1):
        sums=[h(0,1,b)+h(2,3,b),h(0,2,b)+h(1,3,b),h(0,3,b)+h(1,2,b)]
        pairs['choice']+=list(combinations(sums,2))
    pairs['maximum']=[(x(i,j),np.maximum(h(i,j,0),v(j))) for i,j in o]
    def d(a,b):return 2*(a-b)/(a+b)
    for name,ab in pairs.items():
        raw=np.array([d(a,b) for a,b in ab])
        err=abs(raw).mean(0)
        broken=np.array([abs(d(a,np.roll(b,1,axis=0))) for a,b in ab]).mean(0)
        yield name,err,broken,raw.mean(0)
def report(n,t,rate):
    print('comparison   d80      d50      d20    se50   shifted50   signed50   signedSE')
    pack={}
    for name,err,broken,raw in score(t,rate):
        e=err.mean(0)
        se=err.std(0,ddof=1)/np.sqrt(len(t))
        m=broken.mean(0)
        u=raw.mean(0)
        use=raw.std(0,ddof=1)/np.sqrt(len(t))
        print(f'{name:10}',*(f'{a:8.5f}' for a in [*e,se[1],m[1],u[1],use[1]]))
        pack[name]=[e,m,u]
    return pack
if __name__=='__main__':
    tables=[]
    for n,r,seed in spec:
        t=read(n,r,seed)
        tables.append(report(n,t,14.7338911))
    for key in ['context','compose','distant','choice']:
        e,b,_=tables[-1][key]
        print(key,'smaller at largest:',bool(e[1]<tables[0][key][0][1]),'smaller than broken:',bool(e[1]<b[1]))
    for rate in [14.7265637,15.390598]:
        print('Sensitivity: N',n,'rate',rate)
        report(n,t,rate)
