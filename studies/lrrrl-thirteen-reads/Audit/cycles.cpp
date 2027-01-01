#include "pre.h"
#include <omp.h>
int main(){
 boot();
 long long cnt=0,good=0,det=0,most=0;
 #pragma omp parallel for schedule(dynamic,20) reduction(+:cnt,good,det) reduction(max:most)
 for(int a=0;a<(int)sides.size();a++){
    auto &x=sides[a];if(x.choices.empty())continue;
    for(int b:outgoing[x.dst])if(b>=a)
    for(int c:outgoing[sides[b].dst])if(c>=a)
    for(int d:closing[sides[c].dst*N+x.src])if(d>=a){
      cnt++;
      if(!ordered(a,b,c,d))continue;
      good++;
      long long p=x.choices.size()*sides[b].choices.size()*sides[c].choices.size()*sides[d].choices.size();
      det+=p;most=max(most,p);
    }
    if(a%20000==0)cerr<<a<<" "<<cnt<<" "<<good<<" "<<det<<" "<<now()<<endl;
 }
 cerr<<"result "<<cnt<<" "<<good<<" "<<det<<" "<<most<<" "<<now()<<endl;
}
