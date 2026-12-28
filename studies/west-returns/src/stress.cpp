// Scalar LLRRL all cuts. Update S_d only at the cuts affected by this read.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using L=long long;
int main(int argc,char**argv){
 assert(argc==3);L T=atoll(argv[1]);
 unsigned char grid[128][128]={};
 int s[64]={},dx[]={0,1,0,-1},dy[]={1,0,-1,0},R=0,x=0,y=0,d=0;
 int balances[64]={},large[64]={};L seen[64]={}; L first[64]={};L gate[64]={};int base[64]={};
 int near[2][64];L firstNear[2][64]={};
 for(auto& row:near)for(int&v:row)v=-1000000;
 int top[2][2]={{-10000,-10000},{-10000,-10000}};
 L hist[2][2][12]={},n[2][2]={},when[2][2]={};
 auto f=fopen(argv[2],"w");assert(f);
 fprintf(f,"move,x,y,d,c,r,R,cut,pre\n");
 for(L t=1;t<=T;t++){
  int r=max(max(x+1,-x),max(y+1,-y));assert(r<64);
  auto& b=grid[64+y][64+x];auto c=b;b=(c+1)%5;
  balances[r]+= c==2||c==3?3:-2;
  if(balances[r]>large[r]){large[r]=balances[r];first[r]=t;}
  if(c==2||c==3){seen[r]++;
   for(int h=0;h<r;h++){
    int a=c-2,w=h>=R,v=s[h];
    if(!gate[h]){
     assert(a==0&&v<=-4);
     gate[h]=t;base[h]=v;
    }
    if(v>near[a][h])near[a][h]=v,firstNear[a][h]=t;
    if(v>top[a][w])top[a][w]=v,when[a][w]=t;
    if(v>=-3)fprintf(f,"%lld,%d,%d,%d,%d,%d,%d,%d,%d\n",t,x,y,d,c,r,R,h,v);
    if(v>=-11&&v<=0)hist[a][w][-v]++;
    n[a][w]++;s[h]+=3;
   }
   d=(d+1)%4;
  }else{
   for(int h=0;h<r;h++)s[h]-=2;
   d=(d+3)%4;
  }
  x+=dx[d];y+=dy[d];R=max(R,max(abs(x),abs(y)));
 }
 assert(fclose(f)==0);
 int val[]={0,-2,-4,-1,2};
 int check[64]={};
 for(int i=-64;i<64;i++)for(int j=-64;j<64;j++){
   int r=max(max(i+1,-i),max(j+1,-j));
   for(int h=0;h<r;h++)check[h]+=val[grid[64+j][64+i]];
 }
 assert(!memcmp(check,s,sizeof s));
 for(int i=1;i<=R+1;i++){assert(s[i-1]-s[i]==balances[i]);printf("ring %d turns %lld peak %d first %lld end %d\n",i,seen[i],large[i],first[i],balances[i]);}
 for(int i=0;i<=R;i++)for(int a=0;a<2;a++)if(firstNear[a][i])printf("cut %d old %d pre %d first %lld\n",i,a+2,near[a][i],firstNear[a][i]);
 for(int i=0;i<=R;i++)if(gate[i])printf("gate %d at %lld before %d\n",i,gate[i],base[i]);
 printf("moves %lld radius %d pose %d %d %d\n",T,R,x,y,d);
 for(int a=0;a<2;a++)for(int w=0;w<2;w++){
  printf("old %d dormant %d right-cut pairs %lld greatest %d first at %lld bins0..11",a+2,w,n[a][w],top[a][w],when[a][w]);
  for(auto v:hist[a][w])printf(" %lld",v);
  puts("");
 }
}
