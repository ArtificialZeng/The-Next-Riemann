// Two deterministic equal-mass hard sphere flows on the 3-torus.
// Only the initial Gibbs sampler and velocity redraws use randomness.
// Compile with clang++ -std=c++17 -O3 -ffp-contract=off spheres.cpp -o spheres
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <queue>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;
using V=array<double,3>;
using Cell=array<int,3>;
V operator+(V x,V y){for(int i=0;i<3;i++)x[i]+=y[i];return x;}
V operator-(V x,V y){for(int i=0;i<3;i++)x[i]-=y[i];return x;}
V operator*(double t,V x){for(double &z:x)z*=t;return x;}
double dot(V x,V y){return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];}
V periodic(V x){for(double &z:x)z-=nearbyint(z);return x;}
void check(bool b,const char *m){if(!b)throw runtime_error(m);}
struct Grid{
 int k;
 vector<vector<int>> a;
 vector<vector<int>> near;
 Grid(int n):k(max(5,int(cbrt(n*2.0)))),a(k*k*k),near(k*k*k){
  check(k/sqrt(n)<1,"cells too narrow");
  for(int i=0;i<k*k*k;i++){
   for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++)
    near[i].push_back(id({i/(k*k)+x,(i/k)%k+y,i%k+z}));
  }
 }
 int id(Cell c)const{int b=0; for(int x:c)b=b*k+(x%k+k)%k;return b;}
 Cell cell(V x)const{Cell c;for(int i=0;i<3;i++)c[i]=int(floor(x[i]*k));return c;}
 void del(int j,int i){
  auto &ls=a[j];auto it=find(ls.begin(),ls.end(),i);check(it!=ls.end(),"missing label");
  *it=ls.back();ls.pop_back();
 }
};
vector<V> sampleX(int n,mt19937_64 &gen,int sweeps){
 Grid g(n); vector<V> x(n); uniform_real_distribution<double> u;
 uniform_int_distribution<int> pick(0,n-1);
 for(int step=0;step<n*(sweeps+1);step++){
  int i=step<n?step:pick(gen);
  if(step>=n)g.del(g.id(g.cell(x[i])),i);
  for(;;){
   V p{u(gen),u(gen),u(gen)};int j=g.id(g.cell(p));bool ok=true;
   for(int b:g.near[j])for(int l:g.a[b]){
    V r=periodic(x[l]-p);if(dot(r,r)<=1.0/n)ok=false;
   }
   if(ok){x[i]=p;g.a[j].push_back(i);break;}
  }
 }
 return x;
}
struct Event{
 double t; int i,j,gi,gj;
 bool operator<(const Event &e)const{return t>e.t;}
};
struct Hit{double t; int i,j;};
struct Path{
 vector<Hit> hits; vector<V> x,v;
};
double gap(V x,V v){return dot(x,v);}
double errorMax=0;
Path run(vector<V> x,vector<V> v,double horizon,bool audit){
 int n=x.size();Grid g(n);double d2=1.0/n;
 vector<int> gen(n);vector<double> t(n),end(n);vector<Cell> c(n);
 priority_queue<Event> q;vector<Hit> hits;
 V mom{};double energy=0;
 for(int i=0;i<n;i++){
  c[i]=g.cell(x[i]);g.a[g.id(c[i])].push_back(i);mom=mom+v[i];energy+=dot(v[i],v[i]);
 }
 auto position=[&](int i,double s){return x[i]+(s-t[i])*v[i];};
 auto face=[&](int i){
  int axis=-1;double f=horizon;
  for(int b=0;b<3;b++)if(v[i][b]!=0){
   double u=double(c[i][b]+(v[i][b]>0))/g.k;
   double y=t[i]+(u-x[i][b])/v[i][b];
   check(y>=t[i]-1e-10,"backward boundary");
   if(y<f){axis=b;f=max(t[i],y);}
  }
  end[i]=f;
  if(axis>=0)q.push({f,i,-1-axis,gen[i],0});
 };
 auto pairEvent=[&](int i,int j){
  if(i>j)swap(i,j);
  double start=max(t[i],t[j]);
  V r=periodic(position(i,start)-position(j,start)),dv=v[i]-v[j];
  double b=dot(r,dv);if(b>=0)return;
  double p=dot(r,r)-d2,z=dot(dv,dv);
  check(p>-1e-9,"overlap in paired cells");
  double disc=b*b-z*p;if(disc<=0)return;
  double u=start+max(0.,p)/(-b+sqrt(disc));
  if(u<min(end[i],end[j]))q.push({u,i,j,gen[i],gen[j]});
 };
 auto touch=[&](int i,int skip,bool init){
  for(int b:g.near[g.id(c[i])])for(int j:g.a[b])
   if(j!=i && j!=skip && (!init||j>i))pairEvent(i,j);
 };
 for(int i=0;i<n;i++)face(i);
 for(int i=0;i<n;i++)touch(i,-1,true);
 double now=0;
 while(!q.empty()){
  auto e=q.top();q.pop();int i=e.i,j=e.j;
  if(e.gi!=gen[i]||(j>=0&&e.gj!=gen[j]))continue;
  check(e.t>=now-1e-10,"backward event");now=e.t;
  x[i]=position(i,now);t[i]=now;gen[i]++;
  if(j<0){
   int axis=-1-j;
   g.del(g.id(c[i]),i);c[i][axis]+=v[i][axis]>0?1:-1;
   g.a[g.id(c[i])].push_back(i);face(i);touch(i,-1,false);
  }else{
   x[j]=position(j,now);t[j]=now;gen[j]++;
   V r=periodic(x[i]-x[j]),dv=v[i]-v[j];
   check(abs(dot(r,r)-d2)<1e-10 && dot(r,dv)<0,"non-contact");
   V impulse=(dot(r,dv)/dot(r,r))*r;
   v[i]=v[i]-impulse;v[j]=v[j]+impulse;
   hits.push_back({now,i,j});face(i);face(j);touch(i,j,false);touch(j,i,false);
  }
 }
 V m1{};double e1=0;
 for(int i=0;i<n;i++){
  x[i]=position(i,horizon);
  e1+=dot(v[i],v[i]);m1=m1+v[i];
  if(audit)for(int j=0;j<i;j++){
   V r=periodic(x[i]-x[j]);check(dot(r,r)>=d2-1e-10,"final overlap");
  }
 }
 errorMax=max({errorMax,abs(e1-energy)/energy,sqrt(dot(mom-m1,mom-m1)/energy)});
 check(errorMax<1e-10,"conservation");
 return {hits,x,v};
}
vector<double> survival(const Path &a,const Path &b,int n,int m,double h){
 vector<double> t(n,h+1);fill(t.begin(),t.begin()+m,0.);
 size_t i=0,j=0;
 while(i<a.hits.size()||j<b.hits.size()){
  if(i<a.hits.size()&&j<b.hits.size()){
   auto x=a.hits[i],y=b.hits[j];
   if(x.i==y.i&&x.j==y.j&&x.t==y.t){i++;j++;continue;}
  }
  bool first=j==b.hits.size()||(i<a.hits.size()&&a.hits[i].t<b.hits[j].t);
  auto x=first?a.hits[i++]:b.hits[j++];
  check(t[x.i]<=x.t||t[x.j]<=x.t,"unexplained split");
  t[x.i]=min(t[x.i],x.t);t[x.j]=min(t[x.j],x.t);
 }
 for(int i=0;i<n;i++)if(t[i]>h)check(a.v[i]==b.v[i]&&a.x[i]==b.x[i],"false survivor");
 sort(t.begin(),t.end());return t;
}
int main(int argc,char **argv){
 if(argc!=6 && argc!=7){cerr<<"spheres N m repetitions seed horizon [slow|fast]\n";return 1;}
 int group=argc==6?0:(string(argv[6])=="slow"?1:2);
 check(!group || string(argv[6])=="slow" || string(argv[6])=="fast","mode");
 int n=atoi(argv[1]),m=atoi(argv[2]),reps=atoi(argv[3]);unsigned seed=stoul(argv[4]);double h=atof(argv[5]);
 check(n>=128&&m>0&&m<n/5&&reps>0&&h>0,"arguments");
 mt19937_64 g(seed);normal_distribution<double> normal;
 cout<<setprecision(13)<<"n,m,rep,hitsA,hitsB,T80,T50,T20,S_end,seed,horizon\n";
 auto speed=[&](){return V{normal(g),normal(g),normal(g)};};
 auto changed=[&](){
  V u=speed();
  while((group==1 && dot(u,u)>1.)||(group==2 && dot(u,u)<6.25))u=speed();
  return u;
 };
 for(int it=0;it<reps;it++){
  vector<V> x=sampleX(n,g,100),v(n);
  for(V &u:v)u=speed();
  if(group)for(int i=0;i<m;i++)v[i]=changed();
  auto a=run(x,v,h,it<2);
  if(it==0){
   auto same=run(x,v,h,true);
   check(survival(a,same,n,0,h)[0]>h,"identity");
   double shortT=.025;auto p=run(x,v,shortT,true);
   for(V &u:p.v)u=(-1.)*u;
   auto rev=run(p.x,p.v,shortT,true);
   double err=0;
   for(int i=0;i<n;i++){
    V dx=periodic(x[i]-rev.x[i]),dv=v[i]+rev.v[i];
    err=max({err,sqrt(dot(dx,dx)),sqrt(dot(dv,dv))});
   }
   cerr<<"short reversal error "<<err<<"\n";check(err<1e-5,"short reversal");
  }
  for(int i=0;i<m;i++)v[i]=changed();
  auto b=run(x,v,h,it<2);
  auto t=survival(a,b,n,m,h);
  auto T=[&](int perc){double z=t[n-(n*perc/100)-1];return z>h?-1.:z;};
  cout<<n<<","<<m<<","<<it<<","<<a.hits.size()<<","<<b.hits.size()<<","<<T(80)<<","<<T(50)<<","<<T(20)<<","<<(t.end()-upper_bound(t.begin(),t.end(),h))/double(n)<<","<<seed<<","<<h<<"\n";
 }
 cerr<<"max conservation error "<<errorMax<<"\n";
}
