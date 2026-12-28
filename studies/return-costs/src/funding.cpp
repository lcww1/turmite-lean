// Minimum gross credit on x=-1. Dijkstra with residual classes.
#include <cstdint>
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
constexpr int states=pow5[9];
constexpr int cap=3*60;
bool read(int &b,int i){
 int a=b/pow5[i]%5;
 b+=(a==4?-4:1)*pow5[i];
 return a==2||a==3;
}

struct Node{int key,back,a,b,y;};
int main(){
 vector<uint8_t> cost(27*states*6,255);
 vector<int> jobs[cap+1];vector<Node> v;
 auto push=[&](int key,int prev,int a,int b,int y){
   int w=6*a+4*b, h=key*6+(a%2)*3+(b%3);
   if(w>cap||cost[h]<=w)return;
   cost[h]=w;
   jobs[w].push_back(int(v.size()));v.push_back({key,prev,a,b,y});
 };
 push(0,-1,0,0,-1);
 int best=cap+1,kbest=-1,seen=0;
 for(int w=0;w<=best&&w<=cap;w++){
  for(size_t idx=0;idx<jobs[w].size();++idx){
   int k=jobs[w][idx];auto [key,prev,a,b0,y0]=v[k];
   if(cost[key*6+(a%2)*3+(b0%3)]<w)continue;
   ++seen;
   int p=key/states;
   if(p==26){
      int prices[]={0,2,4,1,0};int s=0;
      for(int j=0;j<9;j++)s+=prices[key/pow5[j]%5];
      int total=w+9*(a%2)+2*(b0%3)+3*s;
      if(total<best){
        best=total;kbest=k;
        printf("credit %d core %d bottom %d top %d\n",best/3,s,a,b0);
        fflush(stdout);
      }
      continue;
   }
   for(int action=0;action<=8;action+=2){
     int y=action,b=key%states,u=p,low=a,high=b0;
     bool east=true,ok=true;
     for(;;){
       int z=y+((east!=read(b,y))?1:-1);
       if(z<0){low++;break;}
       if(z>8){high++;break;}
       if(read(b,z)!=(z>y))break;
       if(z!=2*(word[u]-'0')+1){ok=false;break;}
       y=outrow[u++];if(u==26)break;
       east=false;
     }
     if(ok)push(u*states+b,k,low,high,action);
   }
  }
 }
 assert(kbest>=0 && best%3==0);
 printf("best %d settled %d\n",best/3,seen);
 vector<int> path;
 for(int k=kbest;k;k=v[k].back)path.push_back(v[k].y);
 reverse(path.begin(),path.end());
 for(int j:path)printf("%d",j);puts("");
}
