// LLRRL segment verification. Compare the entire state including all zero cells.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <string>
#include <fstream>
#include <chrono>
#include <iostream>
using namespace std;
inline void require(bool b,const char* msg){if(!b){fprintf(stderr,"%s\n",msg);abort();}}
#include "gpu.hpp"
struct Seed{int x,y,d,pad;uint8_t a[96*96];};
static_assert(sizeof(Seed)==9232);
int main(int argc,char**argv){
 assert(argc==4);
 long long total=stoll(argv[3]),sum[48]={};
 int len=1<<24,part=1<<20,n=(total+len-1)/len;
 ifstream f(argv[1],ios::binary),g(argv[2],ios::binary);
 vector<Seed> a(n+1);
 assert(f.read((char*)a.data(),n*sizeof(Seed))&&g.read((char*)&a[n],sizeof(Seed)));
 assert(f.get()==EOF&&g.get()==EOF);
 for(int i=0;i<n;i+=4096){
   int m=min(n-i,4096);
   GPU gpu(m,96,(uint32_t*)&a[i]);
   int tail=i+m==n?int(total-(n-1LL)*len):len;
   for(int l=0;l<len;l+=part)gpu.advance(clamp(tail-l,0,part));
   vector<Seed> b(m);vector<uint32_t> stats(260*m);
   gpu.read((uint32_t*)b.data(),stats.data());
   assert(!memcmp(b.data(),a.data()+i+1,m*sizeof(Seed)));
   for(int j=0;j<m*48;j++)sum[j%48]+=stats[j];
   cerr<<i+m<<" / "<<n<<" matched\n";
 }
 cout<<"LLRRL Vulkan matched "<<total<<" moves in "<<n<<" blocks, end "<<a[n].x<<" "<<a[n].y<<" "<<a[n].d<<"\n";
 for(int j=0;j<48;j++)cout<<j<<","<<sum[j]<<"\n";
}
