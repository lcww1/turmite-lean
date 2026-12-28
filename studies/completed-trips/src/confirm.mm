// LLRRL holdout only. Check every 2^24 checkpoint and count all switches by ring.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using L=long long;
struct Seed{int x,y,d,pad;uint8_t board[9216];};
static_assert(sizeof(Seed)==9232);
const char *source=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Seed{int x,y,d,pad;uchar board[9216];};
kernel void run(device Seed *grid [[buffer(0)]], device uint *sum [[buffer(1)]],
 constant uint4 &par [[buffer(2)]],uint id [[thread_position_in_grid]]){
 device Seed &s=grid[id]; int x=s.x,y=s.y,d=s.d;
 uint result[48];for(int k=0;k<48;k++)result[k]=0;
 uint n=id+1==par.x?par.y:1048576u;
 for(uint i=0;i<n;i++){
    int r=max(max(-x,x+1),max(-y,y+1));
    if(r>=46){s.pad=1;return;}
    int j=96*(y+48)+x+48;
    int c=s.board[j];bool right=(c==2||c==3);
    result[r]+=uint(right);result[0]+=uint(r>=22);
    s.board[j]=uchar(c==4?0:c+1);
    d=(d+(right?1:3))%4;
    x+=int(d==1)-int(d==3); y+=int(d==0)-int(d==2);
 }
 s.x=x;s.y=y;s.d=d;
 for(int k=0;k<48;k++)sum[48*id+k]+=result[k];
}
)metal";
int main(int argc,char**argv){@autoreleasepool{
 assert(argc==4);
 constexpr int batch=4096,B=1<<24,D=1<<20;
 constexpr L count=500000000000LL;
 int blocks=(count+B-1)/B,tail=count-(blocks-1LL)*B;
 vector<Seed> v(blocks+1);Seed start;
 auto read=[](const char*name,Seed*out,int n){
   FILE*f=fopen(name,"rb");assert(f&&fread(out,sizeof(Seed),n,f)==size_t(n)&&fgetc(f)==EOF&&!fclose(f));
 };
 read(argv[1],&start,1);read(argv[2],v.data(),blocks);read(argv[3],&v.back(),1);
 assert(!memcmp(v.data(),&start,sizeof(Seed)));
 id<MTLDevice>dev=MTLCreateSystemDefaultDevice();assert(dev);
 NSError*err=nil;
 auto lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:source] options:nil error:&err];
 if(!lib){NSLog(@"%@",err);return 2;}
 auto pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"run"] error:&err];assert(pipe);
 auto queue=[dev newCommandQueue];
 auto a=[dev newBufferWithLength:batch*sizeof(Seed) options:MTLResourceStorageModeShared];
 auto b=[dev newBufferWithLength:batch*48*sizeof(uint32_t) options:MTLResourceStorageModeShared];
 L totals[48]={};double elapsed=0;
 for(int l=0;l<blocks;l+=batch){@autoreleasepool{
    int m=min(batch,blocks-l);memcpy([a contents],v.data()+l,m*sizeof(Seed));memset([b contents],0,m*48*4);
    for(int i=0;i<B;i+=D){@autoreleasepool{
        int args[]={m,l+m==blocks?clamp(tail-i,0,D):D,0,0};
        auto cmd=[queue commandBuffer];auto enc=[cmd computeCommandEncoder];
        [enc setComputePipelineState:pipe];[enc setBuffer:a offset:0 atIndex:0];[enc setBuffer:b offset:0 atIndex:1];
        [enc setBytes:args length:sizeof(args) atIndex:2];
        [enc dispatchThreads:MTLSizeMake(m,1,1) threadsPerThreadgroup:MTLSizeMake(64,1,1)];
        [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
        if(cmd.status!=MTLCommandBufferStatusCompleted){NSLog(@"%@",cmd.error);return 4;}
        elapsed+=cmd.GPUEndTime-cmd.GPUStartTime;
    }}
    auto w=(Seed*)[a contents];auto p=(uint32_t*)[b contents];
    for(int j=0;j<m;j++){
        assert(!w[j].pad&&!memcmp(w+j,&v[l+j+1],sizeof(Seed)));
        for(int r=0;r<48;r++)totals[r]+=p[j*48+r];
    }
    fprintf(stderr,"Matched %d / %d blocks, GPU %.3f s\n",l+m,blocks,elapsed);
 }}
 printf("LLRRL Metal matched %lld moves in %d blocks, end %d %d %d\n",count,blocks,v.back().x,v.back().y,v.back().d);
 for(int r=0;r<48;r++)printf("%d,%lld\n",r,totals[r]);
}}
