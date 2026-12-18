from four import spec,out
import numpy as np
def read(n,r,seed):
    a=np.loadtxt(out/f'four{n}.csv',delimiter=',',skiprows=1)
    assert a.shape==(r*8,17) and np.all(a[:,0]==n) and np.all(a[:,2]==seed)
    assert np.array_equal(a[:,1],np.repeat(np.arange(r),8))
    assert np.array_equal(a[:,3],np.tile(np.repeat([0,1],4),r))
    assert np.array_equal(a[:,4],np.tile(np.arange(4)-1.5,2*r))
    assert np.all(abs((np.log(np.sqrt(n))+a[:,4])/14.7338911-a[:,5])<1.e-12)
    assert np.all(np.isfinite(a)) and np.all(a[:,6:]%1==0) and np.all((a[:,6:]>=0)&(a[:,6:]<=n))
    assert float((out/f'four{n}.log').read_text().split()[-1])<1.e-10
    z=a[:,6:].reshape(r,2,4,11)/n
    assert np.all(np.diff(z,axis=2)<=0)
    assert np.all(z[:,:,:,-1:]<=z[:,:,:,6:10])
    for ix,choices in enumerate(((0,1,3),(0,2,4),(1,2,5),(3,4,5))):
        assert np.all(z[:,:,:,ix+6]<=np.min(z[:,:,:,list(choices)],axis=-1))
    return np.stack([z[:,:,:,:6].mean(-1),z[:,:,:,6:10].mean(-1),z[:,:,:,-1]],-1)
def show(n,r,seed):
    z=read(n,r,seed)
    d=z[:,1]-z[:,0]
    se=d.std(0,ddof=1)/np.sqrt(r)
    print('N',n,'trials',r,'initial gap',.5/np.sqrt(n))
    print('s       A4       B4       d4      se4       d3      se3       d2      se2    B4>A4')
    for f,s in enumerate(np.arange(4)-1.5):
        vals=list(z[:,:,f,2].mean(0))+[a for j in (2,1,0) for a in (d[:,f,j].mean(),se[f,j])]
        print(f'{s:4.1f}',*(f'{v:8.5f}' for v in vals),int(sum(d[:,f,2]>0)))
if __name__=='__main__':
    for spec0 in spec:show(*spec0)
