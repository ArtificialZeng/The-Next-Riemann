from run import root,out,sp,TemporaryDirectory,Path,argv
spec=[(256,96,339001),(1024,64,339002),(4096,36,339003),(16384,24,339004)]
def code():
    s=(root/'spheres.cpp').read_text().split('int main(')[0]
    s=s.replace('int n,int m,double h)','int n,int mask,int L,double h)').replace('fill(t.begin(),t.begin()+m,0.);','for(int r=0;r<4*L;r++)if(mask&(1<<(r/L)))t[r]=0.;')
    s=s.replace('sort(t.begin(),t.end());return t;','return t;')
    return s+(root/'four.cpp').read_text()
if __name__=='__main__':
    out.mkdir(exist_ok=True)
    with TemporaryDirectory() as d:
        path=Path(d)
        (path/'four.cpp').write_text(code())
        sp.run(['clang++','-std=c++17','-O3','-ffp-contract=off',str(path/'four.cpp'),'-o',str(path/'sim')],check=True)
        for n,r,seed in spec:
            if len(argv)>1 and str(n) not in argv[1:]:continue
            print(n,r,seed,flush=True)
            with (out/f'four{n}.csv').open('w') as data,(out/f'four{n}.log').open('w') as log:
                sp.run([str(path/'sim'),str(n),str(r),str(seed)],stdout=data,stderr=log,check=True)
