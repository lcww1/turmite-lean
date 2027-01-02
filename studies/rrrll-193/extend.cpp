// Optional search for the 31- and 32-unit savings. This is outside the Lean proof.
// The base and prior files are decoded from the two published row tables.
// Values 1, 2, 3 encode unmarked, marked and unmarked with an R due.
// Values 6 and 7 mark rooms inside and outside. Credits are offset by 78.
// Search each of four entrance patterns in descending budget order.
// For the final four roots keep only the reachable part of the new graph.
#include <sstream>
#include <fstream>
#include <string>
#include <iostream>
#include <algorithm>
#include <vector>
#include <array>
#include <cmath>
using namespace std;
int P,Q,cap,L,R,lim;
struct Fact {int v,i,j;
 int ix()const{return ((v>=6)*8192+(i+40)*90+j+40);}
 int dist()const{return i*i+j*j+(v>=6?1:0);}
};
using State=vector<Fact>;
using Map=array<char,17000>;
bool serves(int w,int v){return v==w||(w>=3&&w<=5&&(v==1||(v>=3&&v<=w)));}
Map indexof(const State &s){Map m={}; for(auto f:s)m[f.ix()]=f.v;return m;}
struct Row{State facts;int c;};
vector<Row> rows;

int loc(Fact f){return 8*f.ix()+f.v;}
struct Node{int id=-1,c=100000;vector<pair<Fact,int>> edges;};
vector<Node> trie(1);
void record(int id){
 int v=0;
 for(auto f:rows[id].facts){
 trie[v].c=min(trie[v].c,rows[id].c);
 int next=0;
 for(auto [g,h]:trie[v].edges)if(loc(g)==loc(f)){next=h;break;}
 if(!next){next=trie.size();trie[v].edges.emplace_back(f,next);trie.emplace_back();}
 v=next;
 }
 trie[v].c=min(trie[v].c,rows[id].c);if(trie[v].id<0||rows[trie[v].id].c>rows[id].c)trie[v].id=id;
}
int search(int v,const Map&m,int c){
 auto &t=trie[v];
 if(t.c>c)return -1;
 if(t.id!=-1&&rows[t.id].c<=c)return t.id;
 for(auto &[f,h]:t.edges)if(serves(m[f.ix()],f.v)){
 int w=search(h,m,c);if(w>=0)return w;}
 return -1;
}
int lookup(const State &s,int c){
 if(c>=cap)return 0;
 static Map m={};for(auto f:s)m[f.ix()]=f.v;
 int id=search(0,m,c);
 for(auto f:s)m[f.ix()]=0;
 return id;
}
using Marks=array<int,4>;
bool close(Marks &m){int p=0,n=0,h=0;for(int i=0;i<4;i++){p^=m[i]==2;if(!m[i])n++,h=i;}
 if(n==1)m[h]=p?1:2;return n||p;}
int x[]={0,1,1,0}, y[]={0,0,1,1};
State forwardState(State s,Marks m,int k){
 State out;
 auto add=[&](Fact f){
 int i=f.i,j=f.j,h=f.v>=6?0:1;
 for(int b=0;b<k;b++){int t=i;i=j;j=h-t;}
 j+=1-h;
 if(abs(i)<29&&abs(j)<29)out.push_back({f.v,-j,i+1});
 };
 for(auto f:s)if(f.v>=6||f.i<0||f.j<0||f.i>1||f.j>1)add(f);
 for(int l=0;l<4;l++)if(m[l])add({m[l],x[l],y[l]});
 add({6,0,0});
 return out;
}
int depth=0;string trace;
int prove(State s,int c);
bool verify(const State &s,int c,bool explore,vector<int>* cert=nullptr){
 auto a=indexof(s);
 Marks m;for(int k=0;k<4;k++)m[k]=a[Fact{1,x[k],y[k]}.ix()];
 int spent=0;for(int k=0;k<4;k++){
 if(!close(m))return true;
 int room=a[Fact{6,x[k]*2-1,y[k]*2-1}.ix()];
 int d=c+P-Q*(spent+1);if(room!=7)spent++;
 for(int b=1;b<=2;b++)if(!m[k]||m[k]==b){
 Marks z=m;z[k]=b;if(!close(z))continue;
 if(room!=6&&d<0){if(explore){cerr<<"bad exit "<<trace<<k+1<<(b==1?'A':'E')<<" residual "<<d<<endl;exit(2);}return false;}
 if(room!=7){
 z[k]=b==1?2:L;
 auto t=forwardState(s,z,k);
 int h=lookup(t,d);
 if(h<0&&explore){trace+=char('1'+k);trace+=b==1?'A':'E';h=prove(t,d);trace.resize(trace.size()-2);}
 if(h<0)return false;
 if(cert)cert->push_back(h);
 }}
 if(m[k]==2)return true;
 m[k]=m[k]>=4?m[k]-1:1;
 }
 return !close(m);
}
int prove(State s,int c){
 if(++depth>300||rows.size()>lim){cerr<<"fail "<<trace<<" "<<rows.size()<<endl;exit(3);}
 if(!verify(s,c,true))abort();
 --depth;
 int t=lookup(s,c);if(t>=0)return t;
 vector<int> cert;
 if(!verify(s,c,false,&cert))abort();
 static Map used={};Marks m;auto a=indexof(s);
 for(int k=0;k<4;k++)m[k]=a[Fact{1,x[k],y[k]}.ix()];
 int i=0;
 for(int k=0;k<4;k++){
 used[Fact{1,x[k],y[k]}.ix()]=1;
 used[Fact{6,x[k]*2-1,y[k]*2-1}.ix()]=1;}
 for(int k=0;k<4;k++){
 if(!close(m))break;
 int room=a[Fact{6,x[k]*2-1,y[k]*2-1}.ix()];
 for(int b=1;b<=2;b++)if(!m[k]||m[k]==b){
 auto z=m;z[k]=b;if(!close(z)||room==7)continue;
 for(auto f:rows[cert[i++]].facts){
 int h=f.v>=6?0:1;
 int p=f.j-1,q=-f.i-1+h;
 for(int v=0;v<k;v++){int t=p;p=h-q;q=t;}
 used[Fact{f.v,p,q}.ix()]=1;
 }}
 if(m[k]==2)break;m[k]=m[k]>=4?m[k]-1:1;}
 s.erase(remove_if(s.begin(),s.end(),[](Fact f){return !used[f.ix()];}),s.end());
 used.fill(0);
 if(!verify(s,c,false))abort();
 sort(s.begin(),s.end(),[](Fact a,Fact b){return a.dist()!=b.dist()?a.dist()<b.dist():loc(a)<loc(b);});
 for(int i=s.size()-1;i>=0;i--){
 auto f=s[i];s.erase(s.begin()+i);
 if(!verify(s,c,false)){
 s.insert(s.begin()+i,f);
 if(f.v>=3&&f.v<=5)for(int h:{1,3,4})if(h<f.v){s[i].v=h;if(verify(s,c,false))break;s[i].v=f.v;}
 }}
 while(c> -22&&verify(s,c-1,false))--c;
 if(rows.size()%10000==0)cerr<<"rows "<<rows.size()<<" "<<trace.size()/2<<" "<<c<<" "<<s.size()<<endl;
 rows.push_back({s,c});record(rows.size()-1);
 return rows.size()-1;
}
int code(Fact f){return (f.v>=6?f.v-2:f.v)+8*(f.j+32)+512*(f.i+32);}
void load(string path){
 ifstream input(path);
 string line;
 while (getline(input,line)){
  istringstream in(line);
  int w,c; State s;
  in>>c;
  while(in>>w){int v=w%8; s.push_back({v>=4?v+2:v,w/512-32,w/8%64-32});}
  rows.push_back({s,c-78});
 }
}
int main(int argc, char** argv){
 bool full=argc>1 && string(argv[1])=="interior";
 P=31;Q=13;L=3;lim=1150000;R=44;
 load("base");load("prior");if(rows.size()!=138834)return 2;cap=rows[0].c;
 if(full)load("new");
 int n=rows.size(),width=full?13:10;
 if(full && n!=378281)return 2;
 for(int i=1;i<n;i++)record(i);
 int target=full?12:13;
 for(int k=full?12:18;k>=target;k--){
 vector<int> id(n,-1),q;
 auto take=[&](int j){
 if(j<n)return j<33628?j:j<138834?j-33628+1000000:j-138834+2000000;
 if(id.size()<rows.size())id.resize(rows.size(),-1);
 if(id[j]==-1){id[j]=(full?3000000:2000000)+q.size();q.push_back(j);}return id[j];};
 for(int x:{2,3})for(int side:{0,1}){
 State s={{x,0,1}};
 for(int i=-width;i<=width;i++)for(int j=-width;j<=width;j++)if((i+j)%2==0){
  if((side==0?i:-j)<0)s.push_back({7,i,j});
  else if(full)s.push_back({6,i,j});
 }
 cerr<<"trying "<<k<<" "<<x<<" "<<side<<" pool "<<rows.size()<<" ";
 int t=lookup(s,k);if(t<0)t=prove(s,k);
 cerr<<take(t)<<" "<<rows[t].c<<endl;
 }
 if(k>target)continue;
 ofstream out("solution");
 int low=100,facts=0;
 for(int i=0;i<q.size();i++){auto&r=rows[q[i]];
 low=min(low,r.c);facts+=r.facts.size();vector<int> links;
 if(!verify(r.facts,r.c,false,&links))abort();
 out<<r.c+78;for(auto f:r.facts)out<<" "<<code(f);out<<" :";for(auto k:links)out<<" "<<take(k);out<<"\n";}
 cerr<<"total "<<q.size()<<" min "<<low<<" facts "<<facts<<endl;
 }
}
