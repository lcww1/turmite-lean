#include <cstdint>
// Independent verification by layers of the central-input count.
// No Pareto pruning. The tail tables enumerate ALL balances within the budget,
// relaxing chronology and allowing arbitrarily distant silent inputs.
#include <cassert>
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
#include <unordered_map>
#include <array>
using namespace std;
const int cap=227,fail=-100000;
using U=uint64_t;
int d[2][cap+1][cap+2],least[2][cap+1];
int val[]={0,-2,-4,-1,2};
int r(int n){return 2*(n/5)+clamp(n%5-2,0,2);}
int l(int n){return n-r(n);}
void tails(){
 for(int a:{0,1}){
   for(int n=0;n<=cap;n++){
    for(int m=0;m<=cap;m++){
     // 0 bottom, 1 top. k controls at first hidden even row.
     int best=fail;
     for(int k=0;k<=n;k++){
        int further=a?l(k):r(k),odd=m+k-further;
        if((a?l(odd):r(odd))!=m)continue;
        int rest;
        if(!k){
          if(!n)rest=0;
          else if(!m)continue; // translate past the initial empty rows
          else rest=d[a][0][n];
        }else rest=d[a][further][n-k];
        if(rest!=fail)best=max(best,rest+val[k%5]+val[odd%5]);
     }
     d[a][m][n]=best;
    }
   }
   for(int m=0;m<=cap;m++){
    int i=0;while(i<=cap&&d[a][m][i]==fail)i++;
    least[a][m]=i;
   }
 }
}
int step(int &board,int y){
 int c=(board>>(3*y))&7;
 board+=(c==4?-4:1)*(1<<(3*y));return c==2||c==3;
}
const int start[]={1,1,1,1,1,1,3,1,1,1,1,3,5,5,3,3,5,5,5,5,3,7,5,5,5,5};
const int after[]={2,2,2,2,2,2,4,4,0,2,0,2,6,6,6,6,6,6,6,2,2,6,6,4,4,4};
struct Parent{int n,y;U p;};
int main(){
 tails();
 unordered_map<U,Parent> seen;seen[0]={0,-1,0};
 vector<U> level={0};int cost=1000,positive=1000,most=-999;
 auto report=[&](U key,int last,int a,int b,int n,int tail0,int tail1,int score){
    cout<<"total "<<(n+tail0+tail1)<<" central "<<n<<" spills "<<a<<" "<<b
        <<" hidden "<<tail0<<" "<<tail1<<" score "<<score<<"\n";
    string s(1,'0'+last);
    while(key!=0){auto q=seen.at(key);s+='0'+q.y;key=q.p;}
    reverse(s.begin(),s.end());cout<<s<<endl;
 };
 for(int n=1;n<=cap&&!level.empty();n++){
    vector<U> next;
    for(U key:level)for(int e=0;e<9;e+=2){
       int board=key&((1<<27)-1),i=(key>>27)&31,below=(key>>32)&255,above=key>>40;
       int y=e,dir=1;bool valid=true;
       while(true){
          int f=step(board,y)?-dir:dir;
          int b=y+f;
          if(b<0){below++;break;}
          if(b>8){above++;break;}
          int lr=step(board,b)?f:-f;
          if(lr<0)break;
          if(b!=start[i]){valid=false;break;}
          y=after[i++];dir=-1;
          if(i==26)break;
       }
       if(!valid)continue;
       int lo=least[0][below],hi=least[1][above],lower=n+lo+hi;
       if(lower>cap)continue;
       if(i==26){
          int cur=14;for(int j=0;j<9;j++)cur+=val[(board>>(3*j))&7];
          if(lower<cost){cost=lower;most=-999;}
          if(lower==cost)most=max(most,cur+d[0][below][lo]+d[1][above][hi]);
          for(int x=lo;x+n+hi<=cap;x++)for(int z=hi;z+n+x<=cap;z++){
             int s=cur+d[0][below][x]+d[1][above][z];
             if(s>0&&x+n+z<positive){positive=x+n+z;report(key,e,below,above,n,x,z,s);}
          }
          continue;
       }
       U packed=board+(U(i)<<27)+(U(below)<<32)+(U(above)<<40);
       if(seen.emplace(packed,Parent{n,e,key}).second)next.push_back(packed);
    }
    if(n%25==0)cerr<<n<<" "<<seen.size()<<" "<<next.size()<<endl;
    if(seen.size()>24000000)return 2;
    swap(level,next);
 }
 cout<<"states "<<seen.size()<<" minimum "<<cost<<" greatest-at-min "<<most<<" first-positive-lower-bound "<<positive<<"\n";
}
