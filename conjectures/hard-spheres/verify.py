"""Integrity, bookkeeping and numerical cross-checks. No gas simulation needed."""
from pathlib import Path
import hashlib, itertools, math, re, subprocess, sys
from math import cos,sin,pi,sqrt
import numpy as np
from scipy.integrate import quad
root=Path(__file__).resolve().parent
for filename in ('frozen.sha256','contrast.sha256','holdout.sha256','contents.sha256'):
    if filename=='contents.sha256' and not (root/filename).exists():
        print("Local working copy without package digest")
        continue
    for line in (root/filename).read_text().splitlines():
        digest,path=line.split('  ')
        assert hashlib.sha256((root/path).read_bytes()).hexdigest()==digest,path
for name in root.glob('*.md'):
    for link in re.findall(r'\]\(([^)\s]+)\)',name.read_text()):
        if '://' not in link and not link.startswith('#'):
            assert (root/link.split('#')[0]).is_file(),(name,link)
for name,cmd in [('statistics',['statistics8.py']),('contrast',['contrast.py','summary']),('precision',['precision.py','summary']),('tube',['tube.py'])]:
    out=subprocess.check_output([sys.executable,*cmd],cwd=root,text=True)
    original=(root/(name+'.txt')).read_text()
    def clean(v):return v.replace('np.True_','True').split()
    assert clean(out)==clean(original),name
for name in ['run'+str(i) for i in range(8)]+[f'{k}{i}' for k in ('slow','fast') for i in (1024,4096,16384)]:
    log=(root/'runs'/(name+'.log')).read_text().splitlines()
    assert len(log)==2 and float(log[0].split()[-1])<1e-5 and float(log[1].split()[-1])<1.663e-14
assert np.loadtxt(root/'precision.csv',skiprows=1,delimiter=',').shape==(124,10)
for n in (256,1024,4096,16384):
    p=(n-1)*4*pi/(3*n**1.5)
    assert n*math.exp(-100*(1-p/(1-p)))<1e-23
A=8*sqrt(pi)*np.array([[1,1/(2*sqrt(6))],[1/(2*sqrt(6)),-1/24]])
assert abs(np.linalg.eigvalsh(A)[1]-8*sqrt(pi)*(23+sqrt(721))/48)<1e-12
# Independent polar integral for the overlap constant of two infinite tubes.
rho=.5
def angular(alpha):
    q=sin(alpha)*cos(alpha)
    return q*q*quad(lambda t:(1+cos(t))/(1-2*rho*q*cos(t))**3,0,pi,epsabs=1e-12,epsrel=1e-12)[0]
C1=(8/pi*(1-rho*rho)**1.5*quad(angular,0,pi/2,epsabs=1e-12,epsrel=1e-12)[0]-pi/3)*4/3
term=total=1.
for j in range(1,61):
    term*=rho*rho*((j+.5)/j)**2
    total+=term
C2=(pi/2*(1-rho*rho)**1.5*total+2*rho/sqrt(1-rho*rho)-pi/3)*4/3
assert abs(C1-C2)<1e-11 and abs(C2-2.71541221577)<1e-10
# Check the two-slot, first-coordinate tape example directly by enumeration.
for n in (2,3,4):
    states=list(itertools.product(range(4),repeat=n))
    def head(x):return x[0]//2,sum(x)%2
    for m in range(n+1):
        prob=0
        for S in itertools.combinations(range(n),m):
            for x in states:
                for new in itertools.product(range(4),repeat=m):
                    y=list(x)
                    for i,j in zip(S,new):y[i]=j
                    prob+=head(x)==head(y)
        prob/=math.comb(n,m)*len(states)*4**m
        assert abs(prob-(.25+.25*(n-m)/n+.5*(m==0)))<1e-13
print('C from angular integral and series',C1,C2)
print('OK. Hashed inputs, local links, 1314 gas pairs, 124 precision replays, tube summary, sampler bounds, compression matrix and tape example.')
