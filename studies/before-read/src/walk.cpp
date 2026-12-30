// Replay all physical moves using blocks aligned with the three original segments.
// The counters start at zero on the blank lattice, and are accumulated in time order.
// Save first-four dates and sparse outward switches with exact home numbers.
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
constexpr L step=1<<24,A=1LL<<38,B=41LL<<34,C=1000000000000LL,D=1500000000000LL,E=3000000000000LL;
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
// Last observed third read among all sites of each fully covered ring.
// In each bin the floor is no larger than r-3 for all still eligible r>=4.
constexpr L last[]={0,24,114,492,1634,7285,13286,37457,131771,239164,838783,1932210,5157434,10619355,33749077,78525638,159683907,588212383,1327928140,2624669610,8337059726,17018909150,46966516619,94392225668,232623636035,562465123840};
int gate(L start){int r=4;while(r<=25&&last[r]<=start)r++;return r-3;}
struct Hit{L t;int r,x,y,d,c,home,idx;};
template<bool save> State go(State s,L lo,L hi,Count &v,const Sum *base,FILE*out,vector<Hit>*hits){
 int j=(s.y+48)*96+s.x+48,d=s.d;
 const int a[4]={96,1,-96,-1};assert(!s.pad);
 for(L L0=lo;L0<hi;L0+=65536){
   int g=gate(L0);L lastMove=min(hi,L0+65536);
   for(L t=L0+1;t<=lastMove;t++){
    int r=rad[j];assert(r<Q);
    int old=s.c[j];int q=++v.n[j];
    v.y[r]+=((old&2)!=0);
    if(!save&&r>=g&&(old&2)){
        int x=j%96-48,y=j/96-48;
        int pre=max(abs(x+(d==2||d==3)),abs(y+(d==1||d==2)));
        if(pre<r)hits->push_back({t,r,x,y,d,old,int(v.y[1]),int(v.y[r])});
    }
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
 }
 s.x=j%96-48;s.y=j/96-48;s.d=d;
 return s;
}
int main(int argc,char**argv){
 assert(argc==3 || argc==4 || argc==6);init();
 string dir=argv[1],prefix=argv[2];Sum running={};
 FILE*out=fopen((prefix+".csv").c_str(),"w");assert(out);
 FILE*ev=fopen((prefix+".peaks").c_str(),"w");assert(ev);
 bool follow=argc>=4;
 L beginMove=argc==6?stoll(argv[4]):D,endMove=argc==6?stoll(argv[5]):E;
 if(follow){
    FILE*src=fopen(argv[3],"r");assert(src);int x,y;L n,total=0;
    while(fscanf(src,"%d,%d,%lld",&x,&y,&n)==3){
        int j=96*(y+48)+x+48;assert(0<=j&&j<N&&n>0&&!running.n[j]);
        total+=n;running.n[j]=n;running.y[rad[j]]+=2*(n/5)+clamp(n%5-2,0LL,2LL);
    }
    assert(feof(src)&&!fclose(src)&&total==beginMove);
 }
 vector<string> phases=follow?vector<string>{"test"}:vector<string>{"head","middle","reverse","past"};
 State previous={};
 for(string mode:phases){
   L a=mode=="head"?0:mode=="middle"?A:B,b=mode=="head"?A:mode=="middle"?B:C;
   if(follow){a=beginMove;b=endMove;}else if(mode=="past"){a=C;b=D;}
   auto v=load(dir+"/"+mode+".seeds");auto end=load(dir+"/"+mode+".end");assert(end.size()==1);
   if(mode=="reverse"){reverse(v.begin(),v.end());v.insert(v.begin(),end.front());}
   else v.push_back(end.front());
   if(!follow)assert(!memcmp(&v[0],&previous,sizeof(State)));
   previous=v.back();
   int n=int(v.size())-1;assert(n==(b-a+step-1)/step);
   auto time=[&](int i){return mode=="reverse"?max(a,b-(n-i)*step):min(b,a+i*step);};
   for(int i=0;i<N;i++)assert(running.n[i]%5==v[0].c[i]);
   vector<Count> stats(64);vector<vector<Hit>> hits(64);
   int extra=0;
   for(int start=0;start<n;start+=64){
      int m=min(64,n-start);
      #pragma omp parallel for schedule(dynamic,1)
      for(int k=0;k<m;k++){
        auto &w=stats[k];w={};int i=start+k;hits[k].clear();
        auto res=go<false>(v[i],time(i),time(i+1),w,nullptr,nullptr,&hits[k]);
        assert(!memcmp(&res,&v[i+1],sizeof(State)));
      }
      for(int k=0;k<m;k++){
        auto &w=stats[k];int i=start+k;
        for(auto &hit:hits[k]){
            L y=running.y[1]+hit.home,u=running.y[hit.r]+hit.idx;
            assert(y%2==1&&u%2==1);
            fprintf(ev,"%lld,%lld,%d,%lld,%d,%d,%d,%d\n",hit.t,(y+1)/2,hit.r,(u+1)/2,hit.x,hit.y,hit.d,hit.c);
        }
        for(int z=0;z<N;z++)if(w.n[z]&&running.n[z]<4){
           Count rep={};auto res=go<true>(v[i],time(i),time(i+1),rep,&running,out,nullptr);
           assert(!memcmp(&res,&v[i+1],sizeof(State))&&!memcmp(&rep,&w,sizeof w));extra++;break;
        }
        for(int z=0;z<N;z++)running.n[z]+=w.n[z];
        for(int z=0;z<Q;z++)running.y[z]+=w.y[z];
      }
      if(start%512==0||start+m==n){
        fprintf(stderr,"%s through %lld of %lld replays=%d\n",mode.c_str(),time(start+m),b,extra);fflush(out);fflush(ev);
      }
   }
 }
 assert(!fclose(ev));
 assert(!fclose(out));L total=0;array<L,Q> calc={};
 FILE *f=fopen((prefix+".sites").c_str(),"w");assert(f);
 for(int j=0;j<N;j++){
    L z=running.n[j];if(!z)continue;
    total+=z;calc[rad[j]]+=2*(z/5)+clamp(z%5-2,0LL,2LL);
    fprintf(f,"%d,%d,%lld\n",j%96-48,j/96-48,z);
 }
 assert(!fclose(f)&&running.y==calc&&total==(follow?endMove:D));fprintf(stderr,"confirmed %lld\n",total);
}
