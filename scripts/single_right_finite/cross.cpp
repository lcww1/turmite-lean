// Independent check of the reported first disagreement, clocks and pose.
// Each walker stores colours with the last colour represented by -1.
// Square orientation is counterclockwise, and a candidate scores 4*d+j.
// No proposal from this executable is used by Lean.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int W = 8192;
constexpr int east[4] = {1,0,0,1}, north[4] = {1,1,0,0};
void require(bool ok) { if(!ok) throw std::runtime_error("prefix mismatch"); }

struct Walker {
  int m, x=-1, y=-1, h=0;
  int64_t time=0;
  std::vector<int16_t> colour;
  std::vector<int> changed;
  // -2 denotes untouched storage, equivalent to colour zero.
  Walker():colour(W*W,-2) {}
  int read(int p) const { return colour[p]==-2 ? 0 : colour[p]; }
  void reset(int n) {
    for (int p:changed) colour[p]=-2;
    changed.clear();
    m=n-2; x=-1; y=-1; h=0; time=0;
  }
  int index(int i) const {
    return (W/2+y+north[i])*W + W/2+x+east[i];
  }
  int score() const {
    require(-W/2<=x && x+1<W/2 && -W/2<=y && y+1<W/2);
    int best=4*(m+2);
    for(int j=0;j<4;++j)
      best=std::min(best,4*(m-read(index((h+j)%4)))+j);
    return best;
  }
  void step(int score,bool move) {
    for(int j=0;j<4;++j) {
      int p=index((h+j)%4);
      int v=read(p)+(score+3-j)/4;
      require(v>=-1 && v<=m);
      if(j==score%4) {
        require(v==m);
        if(move) v=-1;
      }
      if(colour[p]==-2) changed.push_back(p);
      colour[p]=static_cast<int16_t>(v);
    }
    h=(h+score%4)%4;
    time+=score;
    if(move) {
      x+=2*east[h]-1;
      y+=2*north[h]-1;
      h=(h+3)%4;
      ++time;
    }
  }
  bool at(int a,int b,int d,int64_t t) const {
    return x+east[h]==a && y+north[h]==b && (4-h)%4==d && time==t;
  }
};
}

int main() {
  Walker a,b;
  int lo,hi,whole,x,y,h;
  int64_t cap,shared,ta,tb;
  unsigned done=0;
  while(std::cin>>lo>>hi>>cap>>shared>>whole>>ta>>tb>>x>>y>>h) {
    require(7<=lo && lo<hi && hi<=689 && 0<=shared && shared<=cap);
    a.reset(lo); b.reset(hi);
    for(int64_t i=0;i<shared;++i) {
      int sa=a.score(),sb=b.score();
      require(sa%4==sb%4);
      a.step(sa,true); b.step(sb,true);
    }
    int sa=a.score(),sb=b.score();
    if(whole) {
      require(shared==cap && sa%4==sb%4);
      a.step(sa,false); b.step(sb,false);
    } else require(sa%4!=sb%4);
    require(a.at(x,y,h,ta) && b.at(x,y,h,tb));
    ++done;
  }
  require(std::cin.eof() && done>0);
  std::cout<<done<<" distinct pairs passed the independent colour replay\n";
}
