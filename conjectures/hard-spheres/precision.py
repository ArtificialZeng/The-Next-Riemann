"""Replay identical binary64 inputs at 113-bit significand precision.
A sensitivity check using the same event algorithm. Needs Boost headers."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
import sys
import numpy as np
root=Path(__file__).resolve().parent
src=(root/'spheres.cpp').read_text()
driver=r'''
int main(int argc,char **argv) {
 int n=atoi(argv[1]),m=atoi(argv[2]),count=atoi(argv[3]);
 mt19937_64 gen(stoul(argv[4])); normal_distribution<double> normal;
 auto velocity=[&](){return V{normal(gen),normal(gen),normal(gen)};};
 double horizon=1.1;
 for(int k=0;k<count;k++){
  auto x=sampleX(n,gen,100); vector<V> v(n); for(V &u:v)u=velocity();
  auto test=[&](vector<V> in){
    vector<fine::V> y(n),z(n);
    for(int i=0;i<n;i++)for(int j=0;j<3;j++){y[i][j]=x[i][j];z[i][j]=in[i][j];}
    return fine::run(y,z,fine::Real(horizon),false);
  };
  auto a=run(x,v,horizon,false);auto qa=test(v);
  for(int i=0;i<m;i++)v[i]=velocity();
  auto b=run(x,v,horizon,false);auto qb=test(v);
  auto d=survival(a,b,n,m,horizon);
  auto q=fine::survival(qa,qb,n,m,fine::Real(horizon));
  auto prefix=[&](const auto &a, const auto &b){
    size_t i=0;
    while(i<min(a.size(),b.size()) && a[i].i==b[i].i && a[i].j==b[i].j)i++;
    return i==a.size() ? horizon : a[i].t;
  };
  cout<<setprecision(16)<<n<<","<<m<<","<<k<<","<<min(prefix(a.hits,qa.hits),prefix(b.hits,qb.hits));
  for(int p:{80,50,20}){
    int i=n-n*p/100-1;check(d[i]<=horizon&&q[i]<=horizon,"censoring");
    cout<<","<<d[i]<<","<<q[i];
  }
  cout<<endl;
 }
}
'''
base=src.split('int main(')[0]
body=base[base.index("using V="):]
body=body[:body.index("vector<V> sampleX")]+body[body.index("struct Event"):]
body=body.replace('double','Real').replace('Real d2=1.0/n','Real d2=Real(1)/n').replace('max(0.,p)','max(Real(0),p)')
body=body.replace("max(5,int(cbrt(n*2.0)))","std::max(5,int(std::cbrt(n*2.0)))").replace("k/sqrt(n)","k/std::sqrt(n)")
body=body.replace('nearbyint(z)','boost::multiprecision::nearbyint(z)')
code='#include <boost/multiprecision/cpp_bin_float.hpp>\n'+base+'\nnamespace fine {\nusing Real=boost::multiprecision::cpp_bin_float_quad;\n'+body+'\n}\n'+driver
target=root/'precision.csv'
if 'summary' not in sys.argv:
    with TemporaryDirectory() as d:
        temp=Path(d)
        (temp/'test.cpp').write_text(code)
        inc=[f'-I{p}' for p in (Path('/opt/homebrew/include'),Path(sys.prefix)/'include') if (p/'boost/multiprecision/cpp_bin_float.hpp').exists()]
        run(['clang++','-std=c++17','-O3','-ffp-contract=off',*inc,str(temp/'test.cpp'),'-o',str(temp/'test')],check=True)
        rows=['n,m,trial,prefix,T80,T80fine,T50,T50fine,T20,T20fine\n']
        for case in [(256,1,64,9411),(1024,1,32,9412),(4096,1,12,9413),(16384,1,4,197906),(4096,64,12,9443)]:
            rows.append(check_output([str(temp/'test'),*map(str,case)],text=True))
        target.write_text(''.join(rows))
data=np.loadtxt(target,delimiter=',',skiprows=1)
for n,m,i in [(256,1,0),(1024,1,1),(4096,1,2),(16384,1,6),(4096,64,5)]:
    z=data[(data[:,0]==n)&(data[:,1]==m)]
    delta=z[:,4::2]-z[:,5::2]
    archive=np.loadtxt(root/f'runs/run{i}.csv',delimiter=',',skiprows=1)
    assert np.max(abs(z[:,4::2]-archive[:len(z),5:8]))<1e-11
    print('N',n,'m',m,'trials',len(z),'median first differing collision pair in either copy, capped at 1.1',round(np.median(z[:,3]),6))
    diff=np.column_stack([delta,delta[:,2]-delta[:,0]])
    for label,x in [('mean',diff.mean(0)),('mean_abs',abs(diff).mean(0)),('max_abs',abs(diff).max(0))]:
        print(label,'double minus fine for T80 T50 T20 width',' '.join(f'{v:.7g}' for v in x))
