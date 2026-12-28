// Whole-state replay of independent CPU checkpoint blocks. Full atlas board,
// +y north, heading N/E/S/W = 0,1,2,3. T is measured after T moves.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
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
constexpr int B=1<<18;
struct Seed{int x,y,d,pad;uint8_t a[128*128];};
struct V{int n,first,last,gap;};
struct Hit{L n=0,first=0,last=0,gap=0,busy=0;};
struct Report{L t=0;int radius=0,phase=0;Seed last={};Hit hits[64]={};};
static_assert(sizeof(Seed)==16400);
const char* source=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Seed{int x,y,d,pad;uchar a[16384];};
kernel void follow(device Seed *seed [[buffer(0)]],device int4 *scores [[buffer(1)]],
 constant int3 &params [[buffer(2)]],uint id [[thread_position_in_grid]]){
 device Seed& s=seed[id];int x=s.x,y=s.y,d=s.d;
 int4 stats[64];for(int i=0;i<64;i++)stats[i]=0;
 int far=0,mx=0,len=int(id)+1==params.y?params.z:262144;
 for(int t=1;t<=len;t++){
  int f=max(int(abs(x+int(d==2||d==3))),int(abs(y+int(d==1||d==2))));
  if(f>=64||abs(x)>=63||abs(y)>=63){s.pad=t;return;}
  int4 a=stats[f];
  if(a.x==0)a.y=t;else a.w=max(a.w,t-a.z);
  a.x++;a.z=t;stats[f]=a;
  far+=int(x<=-32);
  int j=128*(y+64)+x+64;
  int k=s.a[j];s.a[j]=uchar(k==4?0:k+1);
  bool turn=params.x==1?(k==2||k==3):(k==1||k==2);
  d=(d+(turn?1:3))&3;
  x+=int(d==1)-int(d==3);y+=int(d==0)-int(d==2);
  mx=max(mx,int(max(abs(x),abs(y))));
 }
 s.x=x;s.y=y;s.d=d;
 for(int i=0;i<64;i++)scores[id*65+i]=stats[i];
 scores[id*65+64]=int4(mx,far,0,0);
}
)metal";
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
  if(false && c.hits[22].n<=limit(c.phase,22) && expected[22].n>limit(c.phase,22)){
    auto out=file(log.target+"/crossing.csv","w");
    fprintf(out,"start,prior,after,length\n%lld,%lld,%lld,%d\n",c.t,c.hits[22].n,expected[22].n,len);
    assert(!fclose(out));
    save(log.target+"/crossing-start.bin",c.last);
    save(log.target+"/crossing-end.bin",after);
  }
  FILE* edge=nullptr;
  if(rare){
    string stem=log.target+"/block-"+to_string(c.t);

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
    if(s.x<=-32){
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
int main(int argc,char**argv){@autoreleasepool{
 // phase, block file, endpoint file, directory, old progress or -, new progress, last block size
 assert(argc==8);int p=atoi(argv[1]);assert(p==1||p==2);Report c;
 bool first=string(argv[5])=="-";if(!first)load(argv[5],c);else c.phase=p;
 assert(c.phase==p);Seed end;
 auto loadseeds=[](Seed* dst,int n,FILE *f){
    if(SMALL){
      struct Small{int x,y,d,pad;uint8_t a[9216];} u;
      for(int i=0;i<n;i++){
        assert(fread(&u,sizeof(u),1,f)==1);
        dst[i]=Seed{};dst[i].x=u.x;dst[i].y=u.y;dst[i].d=u.d;dst[i].pad=u.pad;
        for(int y=0;y<96;y++)memcpy(dst[i].a+(y+16)*128+16,u.a+96*y,96);
      }
    }else assert(fread(dst,sizeof(Seed),n,f)==size_t(n));
 };
 FILE* term=file(argv[3],"rb");loadseeds(&end,1,term);assert(fgetc(term)==EOF&&fclose(term)==0);
 FILE *input=file(argv[2],"rb");fseek(input,0,SEEK_END);
 L bytes=ftell(input);assert(bytes>0&&bytes%(SMALL?9232:sizeof(Seed))==0);rewind(input);
 int blocks=bytes/(SMALL?9232:sizeof(Seed)),last=atoi(argv[7]);assert(last>=1&&last<=B);
 Log log(argv[4],first);
 constexpr int batch=2048;
 vector<Seed> z(batch);
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();assert(dev);
 NSError *err=nil;
 auto lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:source] options:nil error:&err];
 if(!lib){NSLog(@"%@",err);return 2;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"follow"] error:&err];assert(pipe);
 auto queue=[dev newCommandQueue];auto a=[dev newBufferWithLength:batch*sizeof(Seed) options:MTLResourceStorageModeShared];
 auto b=[dev newBufferWithLength:batch*65*sizeof(V) options:MTLResourceStorageModeShared];
 double elapsed=0;
 for(int start=0;start<blocks;start+=batch){@autoreleasepool{
   int size=min(blocks-start,batch);
   loadseeds(z.data(),size,input);
   memcpy([a contents],z.data(),sizeof(Seed)*size);
   int args[]={p,size,start+size==blocks?last:B,0};
   auto cmd=[queue commandBuffer];auto enc=[cmd computeCommandEncoder];
   [enc setComputePipelineState:pipe];[enc setBuffer:a offset:0 atIndex:0];[enc setBuffer:b offset:0 atIndex:1];
   [enc setBytes:args length:sizeof(args) atIndex:2];
   [enc dispatchThreads:MTLSizeMake(size,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];
   [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
   if(cmd.status!=MTLCommandBufferStatusCompleted){NSLog(@"%@",cmd.error);return 4;}
   elapsed+=cmd.GPUEndTime-cmd.GPUStartTime;
   auto dst=(Seed*)[a contents];auto sums=(V*)[b contents];
   for(int i=0;i<size;i++){
    assert(!memcmp(&c.last,&z[i],sizeof(Seed)));
    assert(!dst[i].pad);
    merge(c,dst[i],sums+i*65,start+i+1==blocks?last:B,log);
    if((c.t&(c.t-1))==0||start+i+1==blocks)log.checkpoint(c);
   }
 }}
 assert(fclose(input)==0&&!memcmp(&c.last,&end,sizeof end));save(argv[6],c);
 printf("p=%d moves=%lld blocks=%d maxRadius=%d maxHeavy=%d end=%d,%d,%d matched %.3fs\n",p,c.t,blocks,c.radius,log.largest(c),end.x,end.y,end.d,elapsed);
}}
