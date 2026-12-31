#include <array>
#include <vector>
#include <string>
#include <iostream>
#include <map>
#include <stdexcept>
#include <cstdlib>
using namespace std;
using Record=array<int,5>;
int main(int argc,char **argv) {
 if(argc!=3)return 2;
 const string word=argv[1];const int n=word.size(), N=2048;
 if(!n||n>255||word.find_first_not_of("LR")!=string::npos)return 2;
 const long long stop=stoll(argv[2]);
 vector<unsigned char> grid(N*N);
 constexpr int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
 const int px[]={0,1,1,0}, py[]={0,0,-1,-1};
 auto cell=[&](int x,int y)->unsigned char&{
 if(abs(x)>=N/2||abs(y)>=N/2) throw runtime_error("window exceeded");
 return grid[(y+N/2)*N+x+N/2];};
 int h=0,x=0,y=0;
 map<Record,long long> seen;
 for(long long t=0;t<stop;++t){
 if(px[h]==x&&py[h]==y){
 Record record{h,cell(0,0),cell(1,0),cell(1,-1),cell(0,-1)};
 seen.try_emplace(record,t);}
 auto& s=cell(x,y);
 h=(h+(word[s]=='R'?1:3))%4;
 s=(s+1)%n;
 x+=dx[h];y+=dy[h];
 }
 for(const auto& [record,t]:seen){for(int v:record)cout<<v<<' ';cout<<t<<'\n';}
}
