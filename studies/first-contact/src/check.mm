#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cassert>
#include <vector>
#include <fstream>
#include <cstring>
#include <algorithm>
#include <cstdio>
using namespace std;
struct State { int x,y,d,pad; unsigned char cells[96*96]; };
static_assert(sizeof(State)==9232);
const char *src=R"M(
#include <metal_stdlib>
using namespace metal;
struct State { int x,y,d,pad; uchar c[9216]; };
kernel void check48(device State *s [[buffer(0)]], device uint *sums [[buffer(1)]],
 constant uint2& P [[buffer(2)]],uint i [[thread_position_in_grid]]){
 device State &a=s[i];
 int x=a.x,y=a.y,d=a.d; if(a.pad)return;
 uint len=i+1==P.x?P.y:1048576u;
 uint counts[48];for(uint j=0;j<48;j++)counts[j]=0;
 for(uint k=0;k<len;k++){
   int shell=max(max(-x,x+1),max(-y,y+1));
   if(shell>=48){a.pad=1;return;}
   int j=(y+48)*96+x+48; int c=a.c[j];
   bool turn=(c==2||c==3);
   counts[shell]+=uint(turn);
   counts[0]+=uint(shell>=22);
   a.c[j]=uchar(c==4?0:c+1);
   d=(d+(turn?1:3))&3;
   x+=int(d==1)-int(d==3);y+=int(d==0)-int(d==2);
 }
 a.x=x;a.y=y;a.d=d;
 for(uint j=0;j<48;j++)sums[48*i+j]+=counts[j];
}
)M";
int main(int argc,char**argv){ @autoreleasepool {
 assert(argc==4);
 long long total=stoll(argv[3]),sum[48]={}; const int len=1<<24,part=1<<20;
 int n=(total+len-1)/len, tail=total-(n-1LL)*len;assert(n>0&&n<=4096);
 vector<State> data(n+1);
 ifstream f(argv[1],ios::binary),g(argv[2],ios::binary);
 assert(f.read((char*)data.data(),n*sizeof(State))&&g.read((char*)&data[n],sizeof(State)));
 assert(f.get()==EOF&&g.get()==EOF);
 id<MTLDevice> dev=MTLCreateSystemDefaultDevice();assert(dev);
 NSError *e=nil;
 id<MTLLibrary> lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:src] options:nil error:&e];
 if(!lib){NSLog(@"%@",e);return 1;}
 id<MTLComputePipelineState> pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"check48"] error:&e];assert(pipe);
 auto q=[dev newCommandQueue];
 auto a=[dev newBufferWithBytes:data.data() length:n*sizeof(State) options:MTLResourceStorageModeShared];
 auto counts=[dev newBufferWithLength:n*48*sizeof(uint32_t) options:MTLResourceStorageModeShared];
 memset([counts contents],0,[counts length]);
 for(int l=0;l<len;l+=part) {
   auto cmd=[q commandBuffer];auto enc=[cmd computeCommandEncoder];
   uint32_t P[2]={uint32_t(n),uint32_t(clamp(tail-l,0,part))};
   [enc setComputePipelineState:pipe];[enc setBuffer:a offset:0 atIndex:0];
   [enc setBuffer:counts offset:0 atIndex:1];[enc setBytes:P length:sizeof(P) atIndex:2];
   [enc dispatchThreads:MTLSizeMake(n,1,1) threadsPerThreadgroup:MTLSizeMake(32,1,1)];
   [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
   if([cmd status]!=MTLCommandBufferStatusCompleted){NSLog(@"%@",[cmd error]);return 2;}
 }
 assert(!memcmp([a contents],data.data()+1,n*sizeof(State)));
 auto p=(uint32_t*)[counts contents];
 for(int k=0;k<48*n;k++)sum[k%48]+=p[k];
 printf("LLRRL Metal matched %lld moves in %d blocks, end %d %d %d\n",total,n,data[n].x,data[n].y,data[n].d);
 for(int k=0;k<48;k++)printf("%d,%lld\n",k,sum[k]);
 return 0;
}}
