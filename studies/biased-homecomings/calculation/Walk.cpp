// Independent literal upper walk. One upper step costs two physical moves.
// g++ -std=c++17 -O3 Walk.cpp -o walk && ./walk
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <algorithm>
using namespace std;
static int8_t lockAt[2048][2048];
int main(){
  cout<<"seed,moves,completed,signed,four,remaining_locks,radius\n";
  int dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
  for(unsigned seed: {107u,203u,307u}){
    for(auto& row:lockAt) fill(begin(row),end(row),0);
    mt19937_64 g(seed);
    long long H=0,D=0,F=0,Z=0,N=0,M=0,L=0;
    int radius=0,x=0,y=0,dir=0;
    for(long long step=1;step<=200000000LL;++step){
      radius=max(radius,max(abs(x),y));
      assert(radius<1024 && y>=0);
      auto &v=lockAt[y][x+1024];
      int turn=v;
      if(!v){
        uint64_t u;
        do {u=g();} while(u==UINT64_MAX);
        turn=u%3==0?-1:1;
        v=turn;Z+=turn;++M;++N;
      }else{v=0;--N;}
      dir=(dir+turn+4)%4;x+=dx[dir];y+=dy[dir];
      if(y<0){
        assert(dir==2 && x%2!=0);
        ++H; D+=x>0?1:-1; F+=step-L==2;
        L=step;x=y=dir=0;
        assert(2*M==step+N && 2*abs(Z-D)<=N);
      }
      if(step%50000000==0)
        cout<<seed<<','<<2*step<<','<<H<<','<<D<<','<<F<<','<<N<<','<<radius<<endl;
    }
  }
}
