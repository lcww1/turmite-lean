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
struct Seed{int x,y,d,pad;uint8_t a[96*96];};
constexpr int N=16;
struct V{int first,last,in,out,ti,to,unused1,unused2;};
struct Pair{L l=0,r=0;void add(L b,L e){ if(e-b>r-l && e-b>1){l=b;r=e;} }};
struct Report{L t=0;int prev=-1;Seed last={};L when[N]={};Pair inside[N],outside[N];};
const char* source=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Seed{int x,y,d,pad;uchar a[9216];};
kernel void follow(device Seed *seed [[buffer(0)]],device int4 *scores [[buffer(1)]],
 constant int3 &params [[buffer(2)]],uint id [[thread_position_in_grid]]){
 device Seed& s=seed[id];int x=s.x,y=s.y,d=s.d;
 int4 stats[16];int2 loc[16];for(int i=0;i<16;i++){stats[i]=0;loc[i]=0;}int prev=-1;
 int mx=0,len=int(id)+1==params.y?params.z:262144;
 for(int t=1;t<=len;t++){
  int f=max(int(abs(x+int(d==2||d==3))),int(abs(y+int(d==1||d==2))));
  if(f>=48||abs(x)>=47||abs(y)>=47){s.pad=t;return;}
  // Signed first arrival. Each return after a nonempty absence is
  // classified by the side occupied on the preceding pre-turn tick.
  if(t>1 && abs(f-prev)>1){s.pad=t;return;}
  if(f<16){
   int4 a=stats[f];
   if(a.x==0)a.x=prev>f?-t:t;
   else if(prev!=f){
    int gap=t-a.y;
    if(prev<f && gap>a.z){a.z=gap;loc[f].x=t;}
    if(prev>f && gap>a.w){a.w=gap;loc[f].y=t;}
   }
   a.y=t;stats[f]=a;
  }
  prev=f;
  int j=96*(y+48)+x+48;
  int k=s.a[j];s.a[j]=uchar(k==4?0:k+1);
  bool turn=params.x==1?(k==2||k==3):(k==1||k==2);
  d=(d+(turn?1:3))&3;
  x+=int(d==1)-int(d==3);y+=int(d==0)-int(d==2);
  mx=max(mx,int(max(abs(x),abs(y))));
 }
 s.x=x;s.y=y;s.d=d;
 for(int i=0;i<16;i++){
  scores[id*34+2*i]=stats[i];scores[id*34+2*i+1]=int4(loc[i],0,0);}
 scores[id*34+32]=int4(prev,0,0,0);
}
)metal";
FILE *file(const string&name,const char*mode){auto f=fopen(name.c_str(),mode);if(!f){perror(name.c_str());exit(2);}return f;}
template<class T> void load(const string&name,T&z){auto f=file(name,"rb");assert(fread(&z,sizeof z,1,f)==1&&fgetc(f)==EOF&&fclose(f)==0);}
template<class T> void save(const string&name,const T&z){auto f=file(name,"wb");assert(fwrite(&z,sizeof z,1,f)==1&&fclose(f)==0);}
void merge(Report& c,const Seed& after,V* v,int len){
  for(int i=0;i<N;i++){
    auto a=v[i];if(!a.first)continue;
    auto& in=c.inside[i];auto& out=c.outside[i];
    if(c.when[i]){
      L t=c.t+abs(a.first);
      if(t-c.when[i]>1){
        bool away=abs(a.first)==1?c.prev>i:a.first<0;
        (away?out:in).add(c.when[i],t);
      }
    }
    if(a.in)in.add(c.t+a.ti-a.in,c.t+a.ti);
    if(a.out)out.add(c.t+a.to-a.out,c.t+a.to);
    c.when[i]=c.t+a.last;
  }
  c.prev=v[N].first;c.last=after;c.t+=len;
}
int main(int argc,char**argv){@autoreleasepool{
 // phase, block file, endpoint file, directory, old progress or -, new progress, last block size
 assert(argc==8);int p=atoi(argv[1]);assert(p==1||p==2);Report c;
 bool first=string(argv[5])=="-";if(!first)load(argv[5],c);
 assert(p==2);Seed end;load(argv[3],end);
 FILE *input=file(argv[2],"rb");fseek(input,0,SEEK_END);
 L bytes=ftell(input);assert(bytes>0&&bytes%sizeof(Seed)==0);rewind(input);
 int blocks=bytes/sizeof(Seed),last=atoi(argv[7]);assert(last>=1&&last<=B);

 constexpr int batch=2048;
 vector<Seed> z(batch);
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();assert(dev);
 NSError *err=nil;
 auto lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:source] options:nil error:&err];
 if(!lib){NSLog(@"%@",err);return 2;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"follow"] error:&err];assert(pipe);
 auto queue=[dev newCommandQueue];auto a=[dev newBufferWithLength:batch*sizeof(Seed) options:MTLResourceStorageModeShared];
 auto b=[dev newBufferWithLength:batch*(N+1)*sizeof(V) options:MTLResourceStorageModeShared];
 double elapsed=0;
 for(int start=0;start<blocks;start+=batch){@autoreleasepool{
   int size=min(blocks-start,batch);
   assert(fread(z.data(),sizeof(Seed),size,input)==size_t(size));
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
    merge(c,dst[i],sums+i*(N+1),start+i+1==blocks?last:B);
   }
 }}
 assert(fclose(input)==0&&!memcmp(&c.last,&end,sizeof end));save(argv[6],c);
 FILE *out=file(argv[4],"w");
 fprintf(out,"r,side,left,right,absent\n");
 for(int i=0;i<N;i++)for(int side=0;side<2;side++){
   auto a=side?c.outside[i]:c.inside[i];
   if(a.r)fprintf(out,"%d,%s,%lld,%lld,%lld\n",i,side?"outside":"inside",a.l,a.r,a.r-a.l-1);
 }
 assert(!fclose(out));
 printf("moves=%lld blocks=%d matched %.3fs\n",c.t,blocks,elapsed);
}}
