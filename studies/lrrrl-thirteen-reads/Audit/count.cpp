#include "pre.h"
#include <omp.h>
using Q=array<int,4>;
int main(){
 boot();
 auto f=fopen("cells.bin","wb");assert(f);
 long long n=0,m=0,unique=0;
 #pragma omp parallel
 {
 vector<Q> buf;
 auto flush=[&](){
  #pragma omp critical
  {fwrite(buf.data(),sizeof(Q),buf.size(),f);}
  buf.clear();
 };
 #pragma omp for schedule(dynamic,32) reduction(+:n,m,unique)
 for(int a=0;a<(int)sides.size();a++){
    auto &x=sides[a];if(x.choices.empty())continue;
    for(int b:outgoing[x.dst])if(b>=a)
    for(int c:outgoing[sides[b].dst])if(c>=a)
    for(int d:closing[sides[c].dst*N+x.src])if(d>=a){
      if(!ordered(a,b,c,d))continue;
      ++m;bool success=false;
      for(int i:x.choices)
      for(int j:sides[b].choices)if(match(i,j))
      for(int k:sides[c].choices)if(match(j,k))
      for(int l:sides[d].choices)if(match(k,l)&&match(l,i)){
        if(fits(i,j,k,l)){
           ++n;success=true;buf.push_back({i,j,k,l});
           if(buf.size()>100000)flush();
        }
      }
      unique+=success;
    }
    if(a%10000==0)cerr<<a<<" "<<m<<" "<<unique<<" "<<n<<" "<<now()<<endl;
 }
 flush();
 }
 fclose(f);cerr<<"result "<<m<<" "<<unique<<" "<<n<<" "<<now()<<endl;
}
