// LRLRRR on an infinite blank plane. East/north coordinates. Tiled short
// runs inside the tile, no periodic edges. Each cell stores its last write.
#include <cstdint>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t;
constexpr int S=256;
using Tile=vector<U>;
int floorDiv(int x){return x<0?(x-S+1)/S:x/S;}
int main(){
    unordered_map<U,Tile> plane;
    int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
    U start=12676236633ULL, end=12676734247ULL; // D + S_167
    int x=0,y=0,h=0;
    cout<<"offset,x,y,h,read,previous\n";
    for(U t=0;t<end;){
        int tx=floorDiv(x),ty=floorDiv(y);
        U key=U(uint32_t(tx))<<32|uint32_t(ty);
        auto &grid=plane.try_emplace(key,S*S,0).first->second;
        int i=x-tx*S,j=y-ty*S;
        do{
            auto &cell=grid[j*S+i];auto c=cell&7;
            if(t==12676478447ULL && (x!=1870 || y!=1057 || h!=1))throw runtime_error("entry");
            if(t>=start)cout<<t-start<<','<<x<<','<<y<<','<<h<<','<<c<<','<<(int64_t(cell>>3)-1)<<'\n';
            h=(h+((c==0||c==2)?3:1))&3;
            cell=((++t)<<3)|((c+1)%6);
            x+=dx[h];y+=dy[h];i+=dx[h];j+=dy[h];
        }while(t<end && unsigned(i)<S && unsigned(j)<S);
    }
    if(x!=2050||y!=1117||h!=1||!cout.good())throw runtime_error("endpoint");
}
