"""Summarize the groups and compare the held-out predictions recorded in holdout.md."""
from simulate import cases, out
from holdout import extra
import numpy as np
import math

target=0.1960194
rate=14.7338911
print("n m runs mean_T50 sd_T50 mean_width sd_width pct_above_target centered_mean centered_se collision_rate")
metrics=[]
for i,(n,m,reps,seed,horizon) in enumerate(cases+extra):
    data=np.loadtxt(out/f"run{i}.csv",delimiter=",",skiprows=1)
    assert data.shape==(reps,11)
    assert np.all(data[:,0]==n) and np.all(data[:,1]==m) and np.all(data[:,9]==seed)
    assert np.all(data[:,2]==np.arange(reps)) and np.all(data[:,10]==horizon)
    assert np.all(data[:,5:8]>0) and np.all(np.diff(data[:,5:8],axis=1)>0)
    assert "max conservation error" in (out/f"run{i}.log").read_text()
    center=data[:,6]*rate-math.log(n/m)
    width=data[:,7]-data[:,5]
    W=width.mean()
    S=width.std(ddof=1)
    C=center.mean()
    metrics.append((abs(W-target),S,C))
    collision=np.mean(data[:,3]+data[:,4])/n/horizon
    print(n,m,reps,*(f'{u:.6f}' for u in (data[:,6].mean(),data[:,6].std(ddof=1),W,S,100*(W/target-1),C,center.std(ddof=1)/math.sqrt(reps),collision)))
print("total", sum(x[2] for x in cases+extra))
for i,j in [(2,6),(5,7)]:
    print(f"Extension {i}->{j}: width error, width sd, centered time all forecast to fall. Observed", [b<a for a,b in zip(metrics[i],metrics[j])])
print("Constant rate comparison, width",math.log(16)/(8*math.sqrt(math.pi)))
