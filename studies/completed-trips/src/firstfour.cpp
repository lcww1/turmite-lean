// Replay all physical moves using blocks aligned with the three original segments.
// The counters start at zero on the blank lattice, and are accumulated in time order.
// Compact certificate per site for each of its first four reads. Y is the exact vector
// of crossing counts up to and including that move.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <fstream>
#include <cstring>
#include <string>
#include <algorithm>
using namespace std;
using L=long long;
constexpr int N=96*96,Q=48;
constexpr L step=1<<24,A=1LL<<38,B=41LL<<34,C=1000000000000LL;
struct State{int x,y,d,pad;uint8_t c[N];};
static_assert(sizeof(State)==9232);
struct Count{array<uint32_t,N> n;array<uint32_t,Q> y;};
struct Sum{array<L,N> n;array<L,Q> y;};
uint8_t rad[N];
void init(){
 for(int j=0;j<N;j++){
    int x=j%96-48,y=j/96-48;
    rad[j]=max({-x,x+1,-y,y+1});
 }
}
vector<State> load(string f){
 ifstream in(f,ios::binary|ios::ate);assert(in.good());
 long sz=in.tellg();assert(sz>0&&sz%sizeof(State)==0);
 vector<State> v(sz/sizeof(State));in.seekg(0);
 assert(in.read((char*)v.data(),sz));return v;
}
template<bool save> State go(State s,L lo,L hi,Count &v,const Sum *base,FILE*out){
 int j=(s.y+48)*96+s.x+48,d=s.d;
 const int a[4]={96,1,-96,-1};assert(!s.pad);
 for(L t=lo+1;t<=hi;t++){
    int r=rad[j];assert(r<Q);
    int old=s.c[j];int q=++v.n[j];
    v.y[r]+=((old&2)!=0);
    if(save && q<=4 && base->n[j]+q<=4){
        int x=j%96-48,y=j/96-48;
        assert(old==base->n[j]+q-1);
        fprintf(out,"%lld,%d,%d,%d,%d,%d",t,x,y,d,old,r);
        for(int k=1;k<=r;k++)fprintf(out,",%lld",base->y[k]+v.y[k]);
        fprintf(out,"\n");
    }
    s.c[j]=old==4?0:old+1;
    d=(d+3+(old&2))&3;
    j+=a[d];
 }
 s.x=j%96-48;s.y=j/96-48;s.d=d;
 return s;
}
int main(int argc,char**argv){
 assert(argc==3 || argc==4);init();
 string dir=argv[1],prefix=argv[2];Sum running={};
 FILE*out=fopen((prefix+".csv").c_str(),"w");assert(out);
 bool follow=argc==4;
 if(follow){
    FILE*src=fopen(argv[3],"r");assert(src);int x,y;L n,total=0;
    while(fscanf(src,"%d,%d,%lld",&x,&y,&n)==3){
        int j=96*(y+48)+x+48;assert(0<=j&&j<N&&n>0&&!running.n[j]);
        total+=n;running.n[j]=n;running.y[rad[j]]+=2*(n/5)+clamp(n%5-2,0LL,2LL);
    }
    assert(feof(src)&&!fclose(src)&&total==C);
 }
 vector<string> phases=follow?vector<string>{"test"}:vector<string>{"head","middle","reverse"};
 for(string mode:phases){
   L a=mode=="head"?0:mode=="middle"?A:B,b=mode=="head"?A:mode=="middle"?B:C;
   if(follow){a=C;b=C+C/2;}
   auto v=load(dir+"/"+mode+".seeds");auto end=load(dir+"/"+mode+".end");assert(end.size()==1);
   if(mode=="reverse"){reverse(v.begin(),v.end());v.insert(v.begin(),end.front());}
   else v.push_back(end.front());
   int n=int(v.size())-1;assert(n==(b-a+step-1)/step);
   auto time=[&](int i){return mode=="reverse"?max(a,b-(n-i)*step):min(b,a+i*step);};
   for(int i=0;i<N;i++)assert(running.n[i]%5==v[0].c[i]);
   vector<Count> stats(128);
   int extra=0;
   for(int start=0;start<n;start+=128){
      int m=min(128,n-start);
      #pragma omp parallel for schedule(dynamic,1)
      for(int k=0;k<m;k++){
        auto &w=stats[k];w={};int i=start+k;
        auto res=go<false>(v[i],time(i),time(i+1),w,nullptr,nullptr);
        assert(!memcmp(&res,&v[i+1],sizeof(State)));
      }
      for(int k=0;k<m;k++){
        auto &w=stats[k];int i=start+k;
        for(int z=0;z<N;z++)if(w.n[z]&&running.n[z]<4){
           Count rep={};auto res=go<true>(v[i],time(i),time(i+1),rep,&running,out);
           assert(!memcmp(&res,&v[i+1],sizeof(State))&&!memcmp(&rep,&w,sizeof w));extra++;break;
        }
        for(int z=0;z<N;z++)running.n[z]+=w.n[z];
        for(int z=0;z<Q;z++)running.y[z]+=w.y[z];
      }
      if(start%512==0||start+m==n){
        fprintf(stderr,"%s through %lld of %lld replays=%d\n",mode.c_str(),time(start+m),b,extra);fflush(out);
      }
   }
 }
 assert(!fclose(out));L total=0;array<L,Q> calc={};
 FILE *f=fopen((prefix+".sites").c_str(),"w");assert(f);
 for(int j=0;j<N;j++){
    L z=running.n[j];if(!z)continue;
    total+=z;calc[rad[j]]+=2*(z/5)+clamp(z%5-2,0LL,2LL);
    fprintf(f,"%d,%d,%lld\n",j%96-48,j/96-48,z);
 }
 assert(!fclose(f)&&running.y==calc&&total==(follow?C+C/2:C));fprintf(stderr,"confirmed %lld\n",total);
}
