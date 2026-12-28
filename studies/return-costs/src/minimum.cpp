// Exact shortest lift under arbitrary resets one column farther in.
// Key = completed flights plus nine base-5 digits. Noncentral trips cost
// the exact number of additional inputs needed to absorb each tail.
// $ c++ -O3 -std=c++20 minimum.cpp -o minimum && ./minimum
#include <cassert>
#include <cstdio>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
const string word="00000010000122112222132222";
constexpr int outrow[]={2,2,2,2,2,2,4,4,0,2,0,2,6,6,6,6,6,6,6,2,2,6,6,4,4,4};
static_assert(size(outrow)==26);
constexpr int pow5[]={1,5,25,125,625,3125,15625,78125,390625,1953125};
constexpr int states=pow5[9],L=308;
int lower(int n){
 if(!n)return 0;
 int k=(n-1)/2;
 return 2+5*k+lower(2*k);
}
int upper(int n){
 if(n<=2)return 0;
 int k=n/3;
 return 5*k-1+upper(3*k-1);
}
struct Entry{
 int key,back,prev;
 unsigned short low,high,num;
 signed char y;
};
bool read(int &b,int i){
 int a=b/pow5[i]%5;
 b+=(a==4?-4:1)*pow5[i];
 return a==2||a==3;
}
int main(){
 assert(word.size()==26);
 vector<int> top(27*states,-1),queue[L];
 vector<Entry> nodes;nodes.reserve(5000000);
 auto push=[&](int key,int back,int a,int b,int n,int y){
    int d=n+lower(a)+upper(b);if(d>=L)return;
    for(int i=top[key];i!=-1;i=nodes[i].prev){
       auto &r=nodes[i];
       if(r.num<=n&&r.low<=a&&r.high<=b)return;
    }
    int k=nodes.size();assert(k<26000000);
    nodes.push_back({key,back,top[key],(unsigned short)a,(unsigned short)b,(unsigned short)n,(signed char)y});
    top[key]=k;queue[d].push_back(k);
 };
 push(0,-1,0,0,0,-1);
 int processed=0;
 for(int d=0;d<L;d++){
  for(int k:queue[d]){
    Entry r=nodes[k];int p=r.key/states;
    if(p==26){
       printf("minimum %d core %d bottom %d top %d remote %d %d popped %d stored %zu\n",
           d,r.num,r.low,r.high,lower(r.low),upper(r.high),processed,nodes.size());
       vector<int> path;
       for(;k!=0;k=nodes[k].back)path.push_back(nodes[k].y);
       reverse(path.begin(),path.end());
       for(int i:path)printf("%d",i);
       puts("");return 0;
    }
    processed++;
    for(int action=0;action<=8;action+=2){
       int y=action,b=r.key%states,u=p,low=r.low,high=r.high;
       bool east=true,ok=true;
       for(;;){
          int v=(east!=read(b,y))?1:-1;
          int z=y+v;
          if(z<0){low++;break;}
          if(z>8){high++;break;}
          if(read(b,z)!=(v==1))break;
          if(z!=2*(word[u]-'0')+1){ok=false;break;}
          y=outrow[u++];if(u==26)break;
          east=false;
       }
       if(ok)push(u*states+b,k,low,high,r.num+1,action);
    }
  }
  if(d%25==0)fprintf(stderr,"%d settled %d stored %zu\n",d,processed,nodes.size());
 }
 return 1;
}
