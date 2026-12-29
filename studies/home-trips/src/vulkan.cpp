// Whole-state replay of independent CPU checkpoint blocks. Full atlas board,
// +y north, heading N/E/S/W = 0,1,2,3. T is measured after T moves.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <string>
using namespace std;
using L=long long;
constexpr int B=1<<20;
struct Seed{int x,y,d,pad;uint8_t a[128*128];};
struct V{int n,first,last,gap;};
struct Hit{L n=0,first=0,last=0,gap=0,busy=0;};
struct Report{L t=0;int radius=0,phase=0;Seed last={};Hit hits[64]={};};
static_assert(sizeof(Seed)==16400);
L limit(int p,int r){return L(19600)*(2*p)*r+350;}
FILE *file(const string&name,const char*mode){auto f=fopen(name.c_str(),mode);if(!f){perror(name.c_str());exit(2);}return f;}
template<class T> void load(const string&name,T&z){auto f=file(name,"rb");assert(fread(&z,sizeof z,1,f)==1&&fgetc(f)==EOF&&fclose(f)==0);}
template<class T> void save(const string&name,const T&z){auto f=file(name,"wb");assert(fwrite(&z,sizeof z,1,f)==1&&fclose(f)==0);}
struct Log{
 string target;
 FILE *hist,*grid,*rows,*milestones;
 Log(string dir,bool first){
   target=dir;
   const char* m=first?"w":"a";
   hist=file(dir+"/layers.csv",m);grid=file(dir+"/grid.csv",m);
   rows=file(dir+"/records.csv",m);milestones=file(dir+"/checkpoints.csv",m);
   if(first){
     fprintf(hist,"R,T,r,visits,threshold,firstHeavy,firstVisit,lastVisit,widestGap\n");
     fprintf(grid,"R,y,colours\n");
     fprintf(rows,"R,T,x,y,d,quarter,visits,threshold,maxHeavy\n");
     fprintf(milestones,"T,R,x,y,d,maxHeavy\n");
   }
 }
 int largest(const Report&c){int m=-1;for(int j=0;j<64;j++)if(c.hits[j].busy)m=j;return m;}
 void record(const Report &c,const Seed&s,L t){
  int R=c.radius,q=(R+3)/4;L sum=0;
  for(int r=0;r<64;r++){
    auto a=c.hits[r];sum+=a.n;
    if(r<=R)fprintf(hist,"%d,%lld,%d,%lld,%lld,%lld,%lld,%lld,%lld\n",R,t,r,a.n,limit(c.phase,r),a.busy,a.first,a.last,a.gap);
    else assert(!a.n);
  }
  assert(sum==t);
  fprintf(rows,"%d,%lld,%d,%d,%d,%d,%lld,%lld,%d\n",R,t,s.x,s.y,s.d,q,c.hits[q].n,limit(c.phase,q),largest(c));
  for(int y=R;y>=-R;y--){
   fprintf(grid,"%d,%d,",R,y);
   for(int x=-R;x<=R;x++)fputc('0'+s.a[(y+64)*128+x+64],grid);
   fputc('\n',grid);
  }
  fflush(grid);fflush(hist);fflush(rows);
 }
 void checkpoint(const Report&c){
  fprintf(milestones,"%lld,%d,%d,%d,%d,%d\n",c.t,c.radius,c.last.x,c.last.y,c.last.d,largest(c));
  fflush(milestones);
 }
 ~Log(){for(auto fp:{hist,grid,rows,milestones})assert(fclose(fp)==0);}
};
void merge(Report& c,const Seed&after,V* v,int len,Log&log){
 bool rare=v[64].n>c.radius||v[64].first>0;bool scan=rare;
 L total=0;Hit expected[64];
 for(int r=0;r<64;r++){
  auto w=v[r];auto a=c.hits[r];
  if(w.n){
    assert(w.last<=len&&w.first>0);total+=w.n;
    if(!a.n)a.first=c.t+w.first;
    else a.gap=max(a.gap,c.t+w.first-a.last);
    a.gap=max(a.gap,L(w.gap));a.last=c.t+w.last;a.n+=w.n;
    if(!a.busy&&a.n>limit(c.phase,r))scan=true;
  }
  expected[r]=a;
 }
 assert(total==len);
 if(scan){
  if(c.hits[25].n<=limit(c.phase,25) && expected[25].n>limit(c.phase,25)){
    auto out=file(log.target+"/crossing.csv","w");
    fprintf(out,"start,prior,after,length\n%lld,%lld,%lld,%d\n",c.t,c.hits[25].n,expected[25].n,len);
    assert(!fclose(out));
    save(log.target+"/crossing-start.bin",c.last);
    save(log.target+"/crossing-end.bin",after);
  }
  FILE* edge=nullptr;
  if(rare){
    string stem=log.target+"/block-"+to_string(c.t);
    save(stem+".bin",c.last);save(stem+"-end.bin",after);
    auto rows=file(log.target+"/rare.csv","a");
    fprintf(rows,"%lld,%d,%d,%d,%d\n",c.t,len,v[64].first,c.radius,max(c.radius,v[64].n));
    assert(!fclose(rows));edge=file(log.target+"/edge.csv","a");
  }
  Seed s=c.last;int peak=0,seen=0;
  const char *word=c.phase==1?"LLRRL":"LRRLL";
  for(int k=1;k<=len;k++){
    L t=c.t+k;
    int fx[]={0,0,1,1},fy[]={0,1,1,0},dx[]={0,1,0,-1},dy[]={1,0,-1,0};
    int r=max(abs(s.x+fx[s.d]),abs(s.y+fy[s.d]));assert(r<64);
    auto &h=c.hits[r];
    if(!h.n)h.first=t;else h.gap=max(h.gap,t-h.last);
    h.last=t;h.n++;
    if(h.n==limit(c.phase,r)+1)h.busy=t;
    auto& color=s.a[(s.y+64)*128+s.x+64];
    if(s.x<=-47){
      assert(edge);seen++;
      fprintf(edge,"%lld,%d,%d,%d,%d,%d\n",t,s.x,s.y,s.d,color,r);
    }
    s.d=(s.d+(word[color]=='L'?3:1))%4;color=(color+1)%5;
    s.x+=dx[s.d];s.y+=dy[s.d];peak=max({peak,abs(s.x),abs(s.y)});
    if(peak>c.radius){assert(peak==c.radius+1);c.radius=peak;log.record(c,s,t);}
  }
  if(edge)assert(!fclose(edge));assert(seen==v[64].first);
  assert(peak==v[64].n&&!memcmp(&s,&after,sizeof s));
  for(int r=0;r<64;r++){
    auto &a=c.hits[r],&b=expected[r];
    assert(a.n==b.n&&a.first==b.first&&a.last==b.last&&a.gap==b.gap);
    assert(bool(a.busy)==(a.n>limit(c.phase,r)));
  }
 }else memcpy(c.hits,expected,sizeof expected);
 c.t+=len;c.last=after;
}
#include <fstream>
#include <chrono>
#include <iostream>
inline void require(bool b,const char* msg){if(!b){fprintf(stderr,"%s\n",msg);abort();}}
#include "gpu.hpp"
int main(int argc,char**argv) {
 assert(argc==8);int p=atoi(argv[1]);assert(p==2);Report c;load(argv[5],c);
 assert(c.phase==p);Seed end;load(argv[3],end);
 FILE *in=file(argv[2],"rb");fseek(in,0,SEEK_END);
 L bytes=ftell(in);assert(bytes>0&&bytes%sizeof(Seed)==0);rewind(in);
 int blocks=bytes/sizeof(Seed),last=atoi(argv[7]);assert(last>=1&&last<=B&&blocks<=4096);
 vector<Seed> z(blocks),dst(blocks);
 vector<V> stats(blocks*65);
 assert(fread(z.data(),sizeof(Seed),blocks,in)==size_t(blocks)&&!fclose(in));
 auto t0=chrono::steady_clock::now();
 GPU gpu(blocks,128,reinterpret_cast<const uint32_t*>(z.data()));
 gpu.advance(last);
 gpu.read(reinterpret_cast<uint32_t*>(dst.data()),reinterpret_cast<uint32_t*>(stats.data()));
 double elapsed=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 assert(!memcmp(&z[0],&c.last,sizeof(Seed)));
 for(int i=0;i<blocks;i++)assert(!memcmp(&dst[i],i+1<blocks?&z[i+1]:&end,sizeof(Seed)));
 Log log(argv[4],false);
 for(int i=0;i<blocks;i++){
    assert(!memcmp(&c.last,&z[i],sizeof(Seed)));
    merge(c,dst[i],stats.data()+i*65,i+1==blocks?last:B,log);
 }
 log.checkpoint(c);
 assert(!memcmp(&c.last,&end,sizeof end));save(argv[6],c);
 printf("p=%d moves=%lld blocks=%d maxRadius=%d maxHeavy=%d end=%d,%d,%d matched %.3fs\n",p,c.t,blocks,c.radius,log.largest(c),end.x,end.y,end.d,elapsed);
}
