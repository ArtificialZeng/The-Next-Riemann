"""Run and summarize the velocity-conditioned test. No fit to data."""
from simulate import ROOT, out, run
import numpy as np
import sys
sizes=[(1024,32,100),(4096,64,64),(16384,128,36)]
def trial(i,mode):
    n,m,reps=sizes[i]
    seed=820060+i*2+int(mode=="fast")
    target=out/f"{mode}{n}"
    if "summary" not in sys.argv:
        with target.with_suffix(".csv").open("w") as stdout,target.with_suffix(".log").open("w") as stderr:
            run([str(ROOT/"spheres"),str(n),str(m),str(reps),str(seed),"1.1",mode],
                stdout=stdout,stderr=stderr,check=True)
    data=np.loadtxt(target.with_suffix('.csv'),delimiter=",",skiprows=1)
    assert data.shape==(reps,11)
    assert np.all(data[:,0]==n) and np.all(data[:,1]==m) and np.all(data[:,9]==seed)
    assert np.all(data[:,5:8]>0) and np.all(np.diff(data[:,5:8],axis=1)>0)
    return np.column_stack([data[:,5:8],data[:,7]-data[:,5]])
if __name__=="__main__":
    print("slow minus fast. Order T80 T50 T20 width")
    for i,(n,m,reps) in enumerate(sizes):
        a,b=trial(i,"slow"),trial(i,"fast")
        print("N",n,"m",m,"runs per group",reps)
        for name,z in [("slow",a.mean(0)),("fast",b.mean(0)),("diff",a.mean(0)-b.mean(0)),
                       ("se",np.sqrt((a.var(0,ddof=1)+b.var(0,ddof=1))/reps))]:
            print(name," ".join(f"{x:.6f}" for x in z),flush=True)
