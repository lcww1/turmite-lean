// Additional physical run. Retain only visits to be read in cycle 1000's bounded neighbourhood.
#include <cstdint>
#include <fstream>
#include <map>
#include <vector>
#include <utility>
#include <iostream>
#include <stdexcept>
using U = std::uint64_t;
constexpr int N=128;
using Block=std::vector<U>;
int tile(int x){return x<0?(x-N+1)/N:x/N;}
int main(){
  U t=0;
  int x=0,y=0,u=0,v=1;
  std::map<std::pair<int,int>,Block> plane;
  std::ios::sync_with_stdio(false);
  std::cout<<"clock,x,y,colour,previous\n";
  while(t<12689640015ULL){
    int a=tile(x),b=tile(y);
    Block &g=plane.try_emplace(std::pair{a,b},N*N,0).first->second;
    while(x>=a*N && x<(a+1)*N && y>=b*N && y<(b+1)*N && t<12689640015ULL){
      U &cell=g[(y-N*b)*N+x-N*a];
      unsigned c=cell%8;
      if(t>=12688815433ULL)std::cout<<t<<','<<x<<','<<y<<','<<c<<','<<(std::int64_t(cell/8)-1)<<'\n';
      int w=("LRLRRR"[c]=='L'?1:-1);
      int h=-v*w;
      v=u*w;u=h;
      cell=8*(t+1)+(c+1)%6;
      x+=u;y+=v;t++;
    }
  }
  if(!std::cout.good())throw std::runtime_error("output");
}
