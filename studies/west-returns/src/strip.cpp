// Counterexample search for a freely driven half-plane with a collar.
#include <unordered_map>
#include <cassert>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
struct Prev {U last; int input;};
int main(int argc,char** argv){
 int H=atoi(argv[1]),W=atoi(argv[2]),h=atoi(argv[3]);
 // width W depth, H is number of admissible odd boundary rows
 int ymin=1-W,ymax=2*H+W-1,L=ymax-ymin+1;
 if(W*L>27)return 1;
 U power[28];power[0]=1;for(int i=1;i<28;i++)power[i]=5*power[i-1];
 int cost[5]={0,-2,-4,-1,2},dx[]={0,1,0,-1},dy[]={1,0,-1,0};
 unordered_map<U,Prev> seen;seen[0]={0,-1};
 vector<U> layer={0};int best=-10000;
 for(int n=0;!layer.empty()&&seen.size()<5000000;n++){
   vector<U> fresh;
   for(U key:layer){
    int c[28]={},s=0;
    for(int j=0;j<W*L;j++){int a=c[j]=key/power[j]%5;s+=j<h*L?min(0,cost[a]):cost[a];}
    for(int p=0;p<H;p++){
     int j=0,score=s,x=0,y=2*p+1,d=1;U t=key;
     for(;x>=0&&x<W&&y>=ymin&&y<=ymax&&j<500;j++){
      int i=x*L+y-ymin,a=t/power[i]%5,b=(a+1)%5;
      t+=power[i]*(b-a);score+=x>=h?cost[b]-cost[a]:min(0,cost[b])-min(0,cost[a]);
      bool right=a==2||a==3;d=(d+(right?1:3))%4;x+=dx[d];y+=dy[d];
      if(x<0){
       if(score>best){best=score;cout<<"H "<<H<<" W "<<W<<" h "<<h<<" n "<<n+1<<" best "<<best<<" states "<<seen.size()<<endl;}
       if(score>0){
        string word(1,'0'+p);U u=key;while(u!=0){word+=char('0'+seen[u].input);u=seen[u].last;}reverse(word.begin(),word.end());
        cout<<"witness "<<word<<endl;return 0;
       }
       if(seen.emplace(t,Prev{key,p}).second)fresh.push_back(t);
      }
     }
    }
   }
   layer.swap(fresh);
 }
 cout<<"states "<<seen.size()<<" exhausted "<<layer.empty()<<endl;
}
