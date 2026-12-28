// Replay consecutive blocks of the LLRRL trajectory in parallel on Metal.
// No padding or extension is accepted. Compare every block's successor pose
// and entire board with the independently generated CPU checkpoints.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <vector>
#include <cassert>
#include <cstring>
#include <algorithm>
#include <climits>
using namespace std;
using L=long long;
const char *src=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Seed {int x,y,d,pad;uchar board[9216];};
kernel void replay(device Seed *s [[buffer(0)]],device int4* sums [[buffer(1)]],
                   uint id [[thread_position_in_grid]]){
   device Seed& b=s[id]; int x=b.x,y=b.y,d=b.d;
   // For the atlas site (x,y) use Miller site (-x,-y). Its opposite
   // time-of-arrival faces are the even-parity NW corners. The larger
   // infinity norm equals max(|x|,|x+1|,|y|,|y+1|).
   int furthest=0; int4 tally[48],soft[48]; // final signed change, max since start, first argmax, total crossings
   for(int j=0;j<48;++j)tally[j]=soft[j]=int4(0,-200000000,0,0);
   for(int step=1;step<=262144;++step){
      int r=max(max(abs(x),abs(x+1)),max(abs(y),abs(y+1)));
      if(r>=48){b.pad=step;return;}
      int a=(y+48)*96+x+48;
      int k=b.board[a]; bool c=(k==2||k==3);
      b.board[a]=uchar((k+1)%5);
      int4 v=tally[r];
      v.x+=c?3:-2;
      if(c){v.w++; if(v.x>v.y){v.y=v.x;v.z=step;}}
      tally[r]=v;
      int4 a2=soft[r];
      a2.x+=c?59:-40;
      if(c && a2.x>a2.y){a2.y=a2.x;a2.z=step;a2.w=v.w;}
      soft[r]=a2;
      d=(d+(c?1:3))&3;
      x+=int(d==1)-int(d==3);
      y+=int(d==0)-int(d==2);
      furthest=max(furthest,int(max(abs(x),abs(y))));
   }
   tally[0].x=furthest; b.x=x;b.y=y;b.d=d;
   for(int j=0;j<48;j++){sums[id*96+j]=tally[j];sums[id*96+j+48]=soft[j];}
}
)metal";
struct Seed {int x,y,d,pad;unsigned char board[9216];};
struct V {int change,peak,t,c;};
#include "records.h"
int main(int argc,char**argv){@autoreleasepool {
 if(argc!=5 && argc!=8)return 2;
 Detail *detail=argc==8?new Detail(argv[5],argv[7]):nullptr;
 int n=atoi(argv[1]);assert(n>=25&&n<=38);
 FILE*input=fopen(argv[2],"rb"),*csv=fopen(argv[3],"w");assert(input&&csv);
 const int batch=2048, blocks=1<<(n-18);
 vector<Seed> z(batch+1);
 auto dev=MTLCreateSystemDefaultDevice(); assert(dev);
 NSLog(@"%@",[dev name]);NSError* error=nil;
 id<MTLLibrary> lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:src] options:nil error:&error];
 if(!lib){NSLog(@"%@",error);return 1;}
 auto pipeline=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"replay"] error:&error];assert(pipeline);
 auto queue=[dev newCommandQueue];
 auto a=[dev newBufferWithLength:batch*sizeof(Seed) options:MTLResourceStorageModeShared];
 auto b=[dev newBufferWithLength:batch*96*sizeof(V) options:MTLResourceStorageModeShared];
 L relax[48]={},rpeak[48],rt[48]={},rc[48]={};fill(rpeak,rpeak+48,LLONG_MIN);
 L peak[48],at[48]={},balance[48]={},crossings[48]={};fill(peak,peak+48,LLONG_MIN);
 fprintf(csv,"T,ring,Z,maxZ,firstMax,crossings,reads,maxRelaxed,firstRelaxed,cAtRelaxed\n");
 Seed previous={};
 for(int start=0;start<blocks;start+=batch){@autoreleasepool{
   int size=min(batch,blocks-start);assert(fread(z.data(),sizeof(Seed),size,input)==size_t(size));
   assert(memcmp(z.data(),&previous,sizeof(Seed))==0);
   memcpy([a contents],z.data(),sizeof(Seed)*size);
   auto cmd=[queue commandBuffer];auto enc=[cmd computeCommandEncoder];
   [enc setComputePipelineState:pipeline];[enc setBuffer:a offset:0 atIndex:0];[enc setBuffer:b offset:0 atIndex:1];
   [enc dispatchThreads:MTLSizeMake(size,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];[enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
   if([cmd status]!=MTLCommandBufferStatusCompleted){NSLog(@"%@",[cmd error]);return 4;}
   auto states=(Seed*)[a contents];auto scores=(V*)[b contents];
   for(int i=0;i<size;i++){
     assert(!states[i].pad);
     if(i+1<size)assert(memcmp(states+i,z.data()+i+1,sizeof(Seed))==0);
     else previous=states[i];
     if(detail)detail->update(start+i,z[i],states[i],scores+i*96);
     for(int j=1;j<48;j++){
       auto s=scores[i*96+j],a2=scores[i*96+j+48];
       if(a2.t>0 && relax[j]+a2.peak>rpeak[j]){
         rpeak[j]=relax[j]+a2.peak;rt[j]=(L(start+i)<<18)+a2.t;rc[j]=crossings[j]+a2.c;
       }
       relax[j]+=a2.change;
       if(s.t>0 && balance[j]+s.peak>peak[j]){peak[j]=balance[j]+s.peak;at[j]=(L(start+i)<<18)+s.t;}
       balance[j]+=s.change;crossings[j]+=s.c;
     }
     int count=start+i+1;
     if((count&(count-1))==0){
       L total=0;
       for(int j=1;j<48;j++){
         L r=(5*crossings[j]-balance[j])/2;total+=r;
         assert(99*crossings[j]-40*r==relax[j]);
         if (r && !crossings[j])fprintf(csv,"%lld,%d,%lld,,,0,%lld,,,\n",L(count)<<18,j,balance[j],r);
         if(crossings[j])fprintf(csv,"%lld,%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",L(count)<<18,j,balance[j],peak[j],at[j],crossings[j],r,rpeak[j],rt[j],rc[j]);
       }assert(total==(L(count)<<18));fflush(csv);
     }
   }
   fprintf(stderr,"verified %d/%d blocks, %.3f GPU seconds in batch\n",start+size,blocks,cmd.GPUEndTime-cmd.GPUStartTime);
 }}
 if(detail){detail->close(argv[6]);delete detail;}
 FILE *end=fopen(argv[4],"wb");assert(end && fwrite(&previous,sizeof(previous),1,end)==1 && fclose(end)==0);
 printf("Final position %d,%d heading %d. %d full successor comparisons.\n",previous.x,previous.y,previous.d,blocks-1);
}}
