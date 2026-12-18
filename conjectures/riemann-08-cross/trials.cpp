int main(int argc,char **argv){
 check(argc==4,"usage: trials N repeats seed");
 int n=atoi(argv[1]),reps=atoi(argv[2]); unsigned seed=stoul(argv[3]);
 mt19937_64 g(seed);normal_distribution<double> normal;
 auto velocity=[&](){return V{normal(g),normal(g),normal(g)};};
 double horizon=1.7;
 cout<<setprecision(16)<<"n,trial,seed,i,j,T80,T50,T20,first,last,hitsA,hitsB,speed0i,speed0j,speed1i,speed1j\n";
 for(int rep=0;rep<reps;rep++){
   auto x=sampleX(n,g,100);
   vector<V> v(n);
   for(int i=2;i<n;i++)v[i]=velocity();
   V A[4],B[2];for(auto &a:A)a=velocity();for(auto &b:B)b=velocity();
   vector<Path> p;
   for(int i=0;i<8;i++){
     v[0]=A[i/2];v[1]=B[i%2];
     p.push_back(run(x,v,horizon,rep==0&&i==0));
   }
   for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
     bool ca=i/2!=j/2,cb=i%2!=j%2;
     auto t=survival(p[i],p[j],n,ca,cb,horizon);
     auto T=[&](int perc){double z=t[n-n*perc/100-1];return z>horizon?-1.:z;};
     cout<<n<<","<<rep<<","<<seed<<","<<i<<","<<j<<","<<T(80)<<","<<T(50)<<","<<T(20)
         <<","<<t[int(ca)+int(cb)]<<","<<t[n-1]<<","<<p[i].hits.size()<<","<<p[j].hits.size();
     for(auto u:{A[i/2],A[j/2],B[i%2],B[j%2]})cout<<","<<sqrt(dot(u,u));
     cout<<"\n";
   }
   cout.flush();
 }
 cerr<<"max conservation error "<<errorMax<<"\n";
}
