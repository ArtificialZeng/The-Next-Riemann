int main(int argc,char **argv){
 check(argc==4,"N repetitions seed");
 int n=atoi(argv[1]),reps=atoi(argv[2]); unsigned seed=stoul(argv[3]);
 int L=int(sqrt(n))/2;check(4*L*L==n,"bad N");
 mt19937_64 g(seed);normal_distribution<double> normal;
 auto velocity=[&](){return V{normal(g),normal(g),normal(g)};};
 double at[4];for(int f=0;f<4;f++)at[f]=(log(n/(2.*L))+f-1.5)/14.7338911;
 double horizon=at[3]+.001;
 cout<<setprecision(16)<<"n,trial,seed,design,s,time,p01,p02,p03,p12,p13,p23,t012,t013,t023,t123,all\n";
 const int design[2][4]={{1,2,4,8},{0,3,5,6}};
 for(int rep=0;rep<reps;rep++){
   auto x=sampleX(n,g,100);vector<V> v(n),alt(4*L);
   for(auto &u:v)u=velocity(); for(auto &u:alt)u=velocity();
   for(int b=0;b<2;b++){
     vector<Path> p;
     for(int mask:design[b]){
       auto w=v;
       for(int j=0;j<4*L;j++)if(mask&(1<<(j/L)))w[j]=alt[j];
       p.push_back(run(x,w,horizon,rep==0&&b==0&&mask==1));
     }
     vector<vector<double>> t;
     for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
       t.push_back(survival(p[i],p[j],n,design[b][i]^design[b][j],L,horizon));
     for(int f=0;f<4;f++){
       long counts[11]={};
       for(int r=0;r<n;r++){
         bool match[4][4]={};int l=0;
         for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
           match[i][j]=t[l][r]>at[f]; counts[l]+=match[i][j];l++;
         }
         for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++){
           int how=match[i][j]+match[i][k]+match[j][k];
           check(how!=2,"not an equivalence");counts[l++]+=(how==3);
         }
         counts[l]+=(match[0][1]&&match[0][2]&&match[0][3]);
       }
       cout<<n<<","<<rep<<","<<seed<<","<<b<<","<<f-1.5<<","<<at[f];
       for(auto a:counts)cout<<","<<a;
       cout<<"\n";
     }
   }
   cout.flush();
 }
 cerr<<"max conservation error "<<errorMax<<"\n";
}
