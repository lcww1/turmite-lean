// Physical blocks start at a full CPU state and must end at the next one.
// Produce occupation counts in fixed atlas axes. Full time intervals aggregate
// exactly, including absences and subinterval excesses spanning block joins.
#import <Metal/Metal.h>
#import <Foundation/Foundation.h>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
using L=long long;
constexpr int N=128, F=8192, C=1024;
struct Seed{int x,y,d,pad;uint8_t a[N*N];};
struct Small{int x,y,d,pad;uint8_t a[96*96];};
static_assert(sizeof(Seed)==16400&&sizeof(Small)==9232);
struct Block{int sum,pref,suff,peak,first,last,gap,finish,radius,turns,home,k;};
static_assert(sizeof(Block)==48);
const char* source=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Seed{int x,y,d,pad;uchar a[16384];};
kernel void explore(device Seed *start[[buffer(0)]],device uint* hist[[buffer(1)]],
 device int4* scores[[buffer(2)]],constant int3 &params[[buffer(3)]],uint id[[thread_position_in_grid]]){
 device Seed& s=start[id];int x=s.x,y=s.y,d=s.d;
 int sum=0,hi=0,lo=0,peak=0,first=0,last=0,gap=0,finish=0,R=0,turns=0,home=0;
 int p=params.x;int stride=params.z;
 for(int t=1;t<=params.y;t++){
  if(abs(x)>=63||abs(y)>=63){s.pad=t;return;}
  int X=x+(d==2||d==3),Y=y+(d==1||d==2);
  if(((X+Y)&1)!=0){s.pad=t;return;}
  hist[((Y+64)*64+((X+64)>>1))*stride+id]++;
  bool atHome=X==0&&Y==0;
  if(atHome){
    home++;
    if(!first)first=t;
    else if(t-last-1>gap){gap=t-last-1;finish=t;}
    last=t;
  }
  int j=128*(y+64)+x+64;int a=s.a[j];s.a[j]=uchar(a==4?0:a+1);
  int phase=a+p;if(phase>=5)phase-=5;
  bool turn=phase>=3;
  turns+=int(turn);
  sum+=20*int(!atHome)-49*int(turn);
  hi=max(hi,sum);lo=min(lo,sum);peak=max(peak,sum-lo);
  d=(d+(turn?1:3))&3;
  x+=int(d==1)-int(d==3);y+=int(d==0)-int(d==2);
  R=max(R,int(max(abs(x),abs(y))));
 }
 s.x=x;s.y=y;s.d=d;
 scores[3*id]=int4(sum,hi,sum-lo,peak);
 scores[3*id+1]=int4(first,last,gap,finish);
 scores[3*id+2]=int4(R,turns,home,0);
}
kernel void totals(device uint* hist[[buffer(0)]],device uint* out[[buffer(1)]],
 constant int3 &params[[buffer(2)]],uint id[[thread_position_in_grid]]){
 uint v=0;for(int j=0;j<params.z;j++)v+=hist[id*params.z+j];out[id]=v;
}
)metal";
FILE* openfile(const string& name,const char* m){
 auto f=fopen(name.c_str(),m); if(!f){perror(name.c_str());exit(2);}return f;
}
struct Stats{
 L T=0,suffix=0,peak=0,last=0,gap=0,finish=0,turns=0,home=0,R=0;
 L h[F]={}; Seed lastState={};
 void update(Block v,int n){
  assert(v.sum==20*(n-v.home)-49*v.turns);
  peak=max({peak,L(v.peak),suffix+v.pref});suffix=max(L(v.suff),suffix+v.sum);
  auto check=[&](L len,L end){if(len>gap){gap=len;finish=end;}};
  if(v.first){
    if(last)check(T+v.first-last-1,T+v.first);
    check(v.gap,T+v.finish);
    last=T+v.last;
  }
  R=max(R,L(v.radius));turns+=v.turns;home+=v.home;T+=n;
  assert(peak<=140);
 }
 void output(const string& dir,int p){
  L n=0,drop=0;int wt[]={0,2,4,6,3};
  for(auto a:lastState.a)drop+=wt[p]-wt[(p+a)%5];
  assert(drop==5*turns-2*T);
  auto g=openfile(dir+"/faces.csv","a");
  for(int j=0;j<F;j++){
    if(!h[j])continue;
    int y=j/64-64,x=j%64*2-64+(y&1);
    n+=h[j];fprintf(g,"%lld,%d,%d,%lld\n",T,x,y,h[j]);
  }
  assert(!fclose(g));assert(n==T&&h[64*64+32]==home);
  auto f=openfile(dir+"/summary.csv","a");
  fprintf(f,"%lld,%lld,%d,%d,%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",T,R,
    lastState.x,lastState.y,lastState.d,home,turns,drop,peak,gap,finish,last);
  assert(!fclose(f));
 }
};
int main(int argc,char**argv){@autoreleasepool{
 assert(argc==8);
 // phase, input block exponent, width, directory, starts, endpoint, prior report
 int p=atoi(argv[1]),exp=atoi(argv[2]),W=atoi(argv[3]);string dir=argv[4];
 assert(p>=0&&p<5&&(exp==18||exp==21)&&(W==96||W==128));int n=1<<exp;
 Stats s;
 if(string(argv[7])!="-"){
  auto f=openfile(argv[7],"rb");assert(fread(&s,sizeof(s),1,f)==1&&fgetc(f)==EOF&&!fclose(f));
 }else{
  auto f=openfile(dir+"/faces.csv","w");fprintf(f,"T,x,y,visits\n");assert(!fclose(f));
  f=openfile(dir+"/summary.csv","w");fprintf(f,"T,R,x,y,d,home,right,netLoss,peak,away,returnMove,lastHome\n");assert(!fclose(f));
 }
 vector<Small> z(C);vector<Seed> seeds(C);
 auto read=[&](FILE* f,Seed* dst,int m){
   if(W==128){assert(fread(dst,sizeof(Seed),m,f)==size_t(m));return;}
   assert(fread(z.data(),sizeof(Small),m,f)==size_t(m));
   for(int i=0;i<m;i++){
     auto& t=dst[i];t.x=z[i].x;t.y=z[i].y;t.d=z[i].d;t.pad=z[i].pad;
     for(int row=0;row<96;row++)memcpy(t.a+(row+16)*128+16,z[i].a+row*96,96);
   }
 };
 auto input=openfile(argv[5],"rb");fseek(input,0,SEEK_END);
 L bytes=ftell(input);rewind(input);
 int stride=W*W+16,b=bytes/stride;assert(b>0&&bytes==L(b)*stride);
 Seed end={};auto e=openfile(argv[6],"rb");read(e,&end,1);assert(fgetc(e)==EOF&&!fclose(e));
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();assert(dev);
 NSError *err=nil;
 auto lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:source] options:nil error:&err];
 if(!lib){NSLog(@"%@",err);return 2;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"explore"] error:&err];assert(pipe);
 auto sum=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"totals"] error:&err];assert(sum);
 auto queue=[dev newCommandQueue];
 auto a=[dev newBufferWithLength:C*sizeof(Seed) options:MTLResourceStorageModeShared];
 auto counts=[dev newBufferWithLength:C*F*4 options:MTLResourceStorageModePrivate];
 auto totals=[dev newBufferWithLength:F*4 options:MTLResourceStorageModeShared];
 auto res=[dev newBufferWithLength:C*sizeof(Block) options:MTLResourceStorageModeShared];
 double elapsed=0;
 for(int start=0;start<b;){@autoreleasepool{
   int m=min(C,b-start);
   while(m>1&&s.T<L(m)*n&&L(m)*n>(1LL<<28))m/=2;
   read(input,seeds.data(),m);
   memcpy([a contents],seeds.data(),m*sizeof(Seed));
   auto cmd=[queue commandBuffer];
   auto clear=[cmd blitCommandEncoder];[clear fillBuffer:counts range:NSMakeRange(0,m*F*4) value:0];[clear endEncoding];
   int args[]={p,n,m};
   auto enc=[cmd computeCommandEncoder];[enc setComputePipelineState:pipe];[enc setBuffer:a offset:0 atIndex:0];
   [enc setBuffer:counts offset:0 atIndex:1];[enc setBuffer:res offset:0 atIndex:2];[enc setBytes:args length:12 atIndex:3];
   [enc dispatchThreads:MTLSizeMake(m,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];[enc endEncoding];
   enc=[cmd computeCommandEncoder];[enc setComputePipelineState:sum];[enc setBuffer:counts offset:0 atIndex:0];
   [enc setBuffer:totals offset:0 atIndex:1];[enc setBytes:args length:12 atIndex:2];
   [enc dispatchThreads:MTLSizeMake(F,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];[enc endEncoding];
   [cmd commit];[cmd waitUntilCompleted];
   if(cmd.status!=MTLCommandBufferStatusCompleted){NSLog(@"%@",cmd.error);return 3;}
   elapsed+=cmd.GPUEndTime-cmd.GPUStartTime;
   Seed* after=(Seed*)[a contents];Block* block=(Block*)[res contents];auto nums=(uint32_t*)[totals contents];
   for(int i=0;i<m;i++){
     assert(!memcmp(&s.lastState,&seeds[i],sizeof(Seed)));assert(!after[i].pad);
     s.update(block[i],n);s.lastState=after[i];
   }
   for(int i=0;i<F;i++)s.h[i]+=nums[i];
   start+=m;
   if(!(s.T&(s.T-1))||!(s.T% (1LL<<32)))s.output(dir,p);
 }}
 assert(!fclose(input)&&!memcmp(&s.lastState,&end,sizeof(Seed)));
 auto out=openfile(dir+"/carry.bin","wb");assert(fwrite(&s,sizeof(s),1,out)==1&&!fclose(out));
 printf("phase %d through %lld blocks %d site and board match %.4fs GPU\n",p,s.T,b,elapsed);
}}
