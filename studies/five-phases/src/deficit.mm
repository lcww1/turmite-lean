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
struct V{int n,first,last,gap;};
struct Hit{L n=0,first=0,last=0,gap=0,busy=0;};
struct Report{
  L t=0;int radius=0,pad=0;Seed last={};int loss[48]={};
};
static_assert(sizeof(Seed)==9232);
const char* source=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Seed{int x,y,d,pad;uchar a[9216];};
kernel void follow(device Seed *seed [[buffer(0)]],device int4 *scores [[buffer(1)]],
 constant int3 &params [[buffer(2)]],uint id [[thread_position_in_grid]]){
 device Seed& s=seed[id];int x=s.x,y=s.y,d=s.d;
 int2 stats[48];for(int i=0;i<48;i++)stats[i]=0;
 int mx=0,len=int(id)+1==params.y?params.z:262144;
 for(int t=1;t<=len;t++){
  int f=int(max(max(abs(x),abs(y)),max(abs(x+1),abs(y+1))));
  if(f>=48){s.pad=1;return;}
  int j=96*(y+48)+x+48;
  int k=s.a[j];s.a[j]=uchar(k==4?0:k+1);
  bool turn=k==2||k==3;
  int2 u=stats[f];u.x+=turn?3:-2;u.y=max(u.x,u.y);stats[f]=u;
  d=(d+(turn?1:3))&3;
  x+=int(d==1)-int(d==3);y+=int(d==0)-int(d==2);
  mx=max(mx,int(max(abs(x),abs(y))));
 }
 s.x=x;s.y=y;s.d=d;
 for(int i=0;i<48;i++)scores[id*49+i]=int4(stats[i],0,0);
 scores[id*49+48]=int4(mx,0,0,0);
}
)metal";
FILE *file(const string&name,const char*mode){auto f=fopen(name.c_str(),mode);if(!f){perror(name.c_str());exit(2);}return f;}
template<class T> void load(const string&name,T&z){auto f=file(name,"rb");assert(fread(&z,sizeof z,1,f)==1&&fgetc(f)==EOF&&fclose(f)==0);}
template<class T> void save(const string&name,const T&z){auto f=file(name,"wb");assert(fwrite(&z,sizeof z,1,f)==1&&fclose(f)==0);}
int normxy(int x,int y){return max(abs(x),abs(y));}
int ring(int x,int y){return max(normxy(x,y),normxy(x+1,y+1));}
void check(const Report& c){
 const int val[]={0,-2,-4,-1,2};int exact[48]={};
 for(int y=-48;y<48;y++)for(int x=-48;x<48;x++){
  auto k=c.last.a[(y+48)*96+x+48];assert(k<5);
  if(k){int j=ring(x,y);assert(j<48);exact[j]+=val[k];}
 }
 assert(!memcmp(c.loss,exact,sizeof exact));
}
void detail(const Report& c,const Seed& end,const V* g,int len,int& worst,int& worstD,L& worstT,int& worstR){
 Seed s=c.last;int sums[48]={},peak[48]={},r=c.radius;
 int dx[]={0,1,0,-1},dy[]={1,0,-1,0};const char *word="LLRRL";
 for(int i=1;i<=len;i++){
  int k=ring(s.x,s.y);assert(k<48);
  auto& a=s.a[(s.y+48)*96+s.x+48];bool right=word[a]=='R';
  a=(a+1)%5;sums[k]+=right?3:-2;peak[k]=max(peak[k],sums[k]);
  s.d=(s.d+(right?1:3))%4;s.x+=dx[s.d];s.y+=dy[s.d];
  r=max(r,normxy(s.x,s.y));
  int q=0;for(int d=r+1;d>=0;--d){
   if(2*d<r && q>worst){worst=q;worstT=c.t+i;worstD=d;worstR=r;}
   q+=c.loss[d]+sums[d];
  }
  assert(r<46 && c.loss[r+2]+sums[r+2]==0);
 }
 assert(!memcmp(&s,&end,sizeof s)&&r==max(c.radius,g[48].n));
 for(int j=0;j<48;j++)assert(sums[j]==g[j].n&&peak[j]==g[j].first);
}
int main(int argc,char**argv){@autoreleasepool{
 // phase, block file, endpoint file, directory, old progress or -, new progress, last block size
 assert(argc==8);int p=atoi(argv[1]);assert(p==1||p==2);Report c;
 bool first=string(argv[5])=="-";if(!first)load(argv[5],c);else assert(p==1);
 assert(p==1);check(c);Seed end;load(argv[3],end);
 FILE *input=file(argv[2],"rb");fseek(input,0,SEEK_END);
 L bytes=ftell(input);assert(bytes>0&&bytes%sizeof(Seed)==0);rewind(input);
 int blocks=bytes/sizeof(Seed),last=atoi(argv[7]);assert(last>=1&&last<=B);
 string root=argv[4];int worst=-999999,worstD=-1,worstR=-1,slow=0,maxBound=-999999,outer=0,maxOuter=-999999;
 L witness=0,orig=c.t;int verified=0;
 auto rows=file(root+"/summary.csv",first?"w":"a");
 auto audit=file(root+"/refined.csv",first?"w":"a");
 if(first){
  fprintf(rows,"start,end,blocks,cpuChecked,rawUpper,upper,d,R,blockOrMove,outerUncertain,outerUpper\n");
  fprintf(audit,"start,length,R,bound,exact,d,atR,move\n");
 }

 constexpr int batch=2048;
 vector<Seed> z(batch);
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();assert(dev);
 NSError *err=nil;
 auto lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:source] options:nil error:&err];
 if(!lib){NSLog(@"%@",err);return 2;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"follow"] error:&err];assert(pipe);
 auto queue=[dev newCommandQueue];auto a=[dev newBufferWithLength:batch*sizeof(Seed) options:MTLResourceStorageModeShared];
 auto b=[dev newBufferWithLength:batch*49*sizeof(V) options:MTLResourceStorageModeShared];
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
    int len=start+i+1==blocks?last:B;
    const V *g=sums+i*49;
    int R=max(c.radius,g[48].n);assert(R<47);
    int bound=-999999,cut=-1,k=0,outerBound=-999999;
    for(int d=47;d>=0;d--){
     if(2*d<R && k>bound){bound=k;cut=d;}
     if(d<R)outerBound=max(outerBound,k);
     assert(g[d].first>=0&&g[d].first>=g[d].n);
     k+=c.loss[d]+g[d].first;
    }
    assert(cut>=0);maxBound=max(maxBound,bound);
    outer+=outerBound>0;maxOuter=max(maxOuter,outerBound);
    int exact=bound,r=R;L at=c.t;
    if(bound>=0 || start+i==0){
      int d=-1;exact=-999999;
      detail(c,dst[i],g,len,exact,d,at,r);slow++;
      assert(exact<=bound);
      fprintf(audit,"%lld,%d,%d,%d,%d,%d,%d,%lld\n",c.t,len,c.radius,bound,exact,d,r,at);
      cut=d;
      if(c.t<262144*8 || exact>=0)save(root+"/start-"+to_string(c.t)+".bin",c.last);
    }
    if(exact>worst){worst=exact;worstD=cut;worstR=r;witness=at;}
    for(int d=0;d<48;d++)c.loss[d]+=g[d].n;
    c.last=dst[i];c.t+=len;c.radius=R;
    if(i==0||i+1==size)check(c);
    verified++;
   }
 }}
 assert(fclose(input)==0&&!memcmp(&c.last,&end,sizeof end));save(argv[6],c);
 assert(verified==blocks);
 fprintf(rows,"%lld,%lld,%d,%d,%d,%d,%d,%d,%lld,%d,%d\n",orig,c.t,blocks,slow,maxBound,worst,worstD,worstR,witness,outer,maxOuter);
 assert(fclose(rows)==0&&fclose(audit)==0);
 printf("Through %lld blocks %d matched GPU %.2fs, refined %d, inner bound %d outer uncertain %d\n",c.t,blocks,elapsed,slow,worst,outer);
}}
