// Finite mirror-ant boxes. c++ -O3 -std=c++17 Box.cpp -o box && ./box > Box.csv
// Output weight sums for R-exterior by number of R tiles and sign at port 0.
// The L-exterior follows by reflection x -> -x and swapping the letters.
#include <iostream>
#include <cassert>
#include <algorithm>
#include <numeric>
using namespace std;
constexpr int M=26;
struct Union {
 int p[2*M];
 int root(int v){while(v!=p[v])v=p[v];return v;}
};
void box(int w,int h){
 int n=w*h; assert(n<=M);
 int next[2][2*M], ends[M][2], count=0, label[2*M]={}, mirror=0;
 for(int u=0;u<=w;++u) if((u-w/2+2*w)%2){label[u]=++count;++mirror;}
 int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
 for(int i=0;i<n;++i){
   int X=i%w-w/2,Y=i/w, parity=(X+Y+2*w)%2;
   for(int j=0;j<2;++j){
     int u=i%w+(j^1^parity),v=Y+j, id=u+(w+1)*v;
     if(!label[id]){label[id]=++count;assert(v);}
     ends[i][j]=label[id]-1;
     for(int R=0;R<2;++R){
       int d=(parity+2*j+(R?1:3))%4,x=X,y=Y,k=0;
       while(true){
         x+=dx[d];y+=dy[d];assert(++k<=4);
         if(y<0){assert(x!=0 || d==2);next[R][2*i+j]=(x>0?-1:-2);break;}
         if(x>=-w/2 && x<w-w/2 && y<h){next[R][2*i+j]=2*(y*w+x+w/2)+d/2;break;}
         d=(d+1)%4;
       }
     }
   }
 }
 long long sums[M+1][2]={}; int offset=0;
 for(unsigned mask=0;mask<(1u<<n);++mask){
   int succ[2*M]; Union uf; iota(uf.p,uf.p+count,0);int power=2*count-mirror;
   for(int i=0;i<n;++i){
     int R=(mask>>i)&1;
     for(int j=0;j<2;++j)succ[2*i+j]=next[R][2*i+j];
     if(!R){
       ++power;
       int u=uf.root(ends[i][0]),v=uf.root(ends[i][1]);
       if(u!=v){if(u>v)swap(u,v);uf.p[v]=u;power-=v<mirror?1:2;}
     }
   }
   int sign=0,loops=0,seen[2*M]={};
   for(int j=0;j<2*n;++j){
     int v=(j+2*(w/2))%(2*n);
     while(v>=0&&!seen[v]){seen[v]=j+1;v=succ[v];}
     if(!j){assert(v<0);sign=(v==-1);}
     if(v>=0&&seen[v]==j+1)++loops;
   }
   if(!mask)offset=power-loops;
   assert(power-loops==offset);
   sums[__builtin_popcount(mask)][sign]+=1LL<<loops;
 }
 for(int k=0;k<=n;k++)cout<<w<<','<<h<<','<<k<<','<<sums[k][0]<<','<<sums[k][1]<<'\n';
 cout.flush();
}
int main(){
 cout<<"width,height,R,left,right\n";
 for(auto [w,h]:{pair{1,1},{3,2},{5,3},{5,4},{7,3},{11,2},{4,2},{4,4},{8,2}})box(w,h);
}
