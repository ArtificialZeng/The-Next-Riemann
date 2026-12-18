"""Rebuild the experiment from the archived hard-sphere solver. Run in a scratch copy."""
import subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory
from sys import argv
root=Path(__file__).resolve().parent
out=root/'runs'
spec=[(256,160,992181),(1024,96,992182),(4096,48,992183),(16384,20,992184)]
def code():
    src=(root/'spheres.cpp').read_text().split('int main(')[0]
    assert src.count("fill(t.begin(),t.begin()+m,0.);")==1
    src=src.replace('int n,int m,double h)','int n,bool ca,bool cb,double h)').replace('fill(t.begin(),t.begin()+m,0.);','if(ca)t[0]=0.; if(cb)t[1]=0.;')
    return src+(root/'trials.cpp').read_text()
if __name__=='__main__':
    out.mkdir(exist_ok=True)
    with TemporaryDirectory() as d:
        path=Path(d)
        (path/'main.cpp').write_text(code())
        sp.run(['clang++','-std=c++17','-O3','-ffp-contract=off',str(path/'main.cpp'),'-o',str(path/'sim')],check=True)
        for n,r,seed in spec:
            if len(argv)>1 and str(n) not in argv[1:]:continue
            print(n,r,seed,flush=True)
            with (out/f'trials{n}.csv').open('w') as data, (out/f'trials{n}.log').open('w') as log:
                sp.run([str(path/'sim'),str(n),str(r),str(seed)],stdout=data,stderr=log,check=True)
