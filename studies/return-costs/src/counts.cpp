// Exact per-site totals. Replay blocks in parallel, then join chronologically.
// A second step implementation uses explicit turns, not the sign recurrence.
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <sstream>
#include <vector>
#include <algorithm>
#include <string>
#include <array>
using namespace std;
using L=long long;
constexpr int N=96*96;
constexpr L block=1<<24,A=1LL<<38,B=41LL<<34,C=1000000000000LL;
struct State{int x,y,d,pad;uint8_t cells[N];};
using Counter=array<uint32_t,N>;
using Total=array<L,N>;
static_assert(sizeof(State)==9232);
vector<State> load(string name){
 FILE *f=fopen(name.c_str(),"rb");assert(f);
 fseek(f,0,SEEK_END);long size=ftell(f);rewind(f);
 vector<State> v(size/sizeof(State));assert(v.size()*sizeof(State)==size);
 assert(fread(v.data(),sizeof(State),v.size(),f)==v.size());assert(fclose(f)==0);return v;
}
State replay(State s,int n,Counter& count){
 int x=48+s.x,y=48+s.y,d=s.d,j=y*96+x,hop[]={96,1,-96,-1};assert(!s.pad);
 for(int a=0;a<n;a++){
   assert(j>=0&&j<N && j%96!=0 && j%96!=95 && j>=96 && j<95*96);
   auto&c=s.cells[j];count[j]++;
   d=(d+(c==2||c==3?1:3))&3;
   c=c==4?0:c+1;j+=hop[d];
 }
 s.x=j%96-48;s.y=j/96-48;s.d=d;return s;
}
void save(FILE *out,L t,const State&s,const Total& sum){
 L check=0;
 for(int j=0;j<N;j++){
    assert(sum[j]%5==s.cells[j]);check+=sum[j];
    if(sum[j]) fprintf(out,"%lld,%d,%d,%lld\n",t,j%96-48,j/96-48,sum[j]);
 }
 assert(check==t);fflush(out);fprintf(stderr,"certified %lld pose %d %d %d\n",t,s.x,s.y,s.d);
}
int main(int argc,char**argv){
 assert(argc==3);string dir=argv[1],part=argv[2];
 vector<State> v=load("work/"+part+".seeds");
 L start=part=="head"?0:part=="middle"?A:B;
 L finish=part=="head"?A:part=="middle"?B:C;
 assert(v.size()==size_t((finish-start+block-1)/block));
 if(part=="reverse"){
   reverse(v.begin(),v.end());v.insert(v.begin(),load("work/reverse.end").at(0));
 }else v.push_back(load("work/"+part+".end").at(0));
 ifstream f(dir+"/studies/layer-visits/llrrl/records.csv");string line;assert(f.good());getline(f,line);
 vector<L> targets;
 while(getline(f,line)){
   replace(line.begin(),line.end(),',',' ');istringstream ss(line);
   int r;L t;ss>>r>>t;assert(r>0 && t>0);
   if(t>start && t<=finish)targets.push_back(t);
 }
 if(part=="reverse")targets.push_back(C);
 Total sum={};
 if(start){
    FILE *in=fopen(("work/count-"+to_string(start)).c_str(),"rb");assert(in);
    assert(fread(&sum,sizeof sum,1,in)==1&&fclose(in)==0);
 }
 for(int j=0;j<N;j++)assert(sum[j]%5==v[0].cells[j]);
 FILE *out=fopen(("work/"+part+".counts").c_str(),"w");assert(out);
 int k=0;int n=int(v.size())-1;
 auto time=[&](int i){return part=="reverse"?max(start,finish-(n-i)*block):min(finish,start+i*block);};
 vector<Counter> bins(192);
 for(int b=0;b<n;b+=192){
   int m=min(n-b,192);
   #pragma omp parallel for schedule(static)
   for(int i=0;i<m;i++){
     int j=b+i;auto&c=bins[i];c.fill(0);
     State u=replay(v[j],int(time(j+1)-time(j)),c);
     assert(!memcmp(&u,&v[j+1],sizeof u));
   }
   for(int i=0;i<m;i++){
     int j=b+i;
     while(k<int(targets.size()) && targets[k]<=time(j+1)){
        assert(targets[k]>time(j));
        Counter sub={};auto u=replay(v[j],int(targets[k]-time(j)),sub);
        Total tmp=sum;for(int a=0;a<N;a++)tmp[a]+=sub[a];
        save(out,targets[k++],u,tmp);
     }
     for(int a=0;a<N;a++)sum[a]+=bins[i][a];
   }
   if((b/192)%10==0)fprintf(stderr,"through %lld\n",time(b+m));
 }
 assert(k==int(targets.size())&&!fclose(out));
 FILE *end=fopen(("work/count-"+to_string(finish)).c_str(),"wb");assert(end);
 assert(fwrite(&sum,sizeof sum,1,end)==1&&!fclose(end));
 fprintf(stderr,"matched %d blocks through %lld\n",n,finish);
}
