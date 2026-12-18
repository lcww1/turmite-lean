// Independent physical-colour pass. Test every possible 32-turn start.
// A hash can locate a candidate. Equality always compares all 32 triples.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {
constexpr int width=8192, sampleSize=65536, length=32;
constexpr int east[]={1,0,0,1}, north[]={1,1,0,0};
using Trace=std::vector<uint32_t>;
struct Block {
  const uint32_t *p;
  bool operator==(const Block &b) const { return std::equal(p,p+length,b.p); }
};
struct Hash {
  size_t operator()(Block b) const {
    uint64_t h=0;
    for (int j=0;j<length;++j) h=h*1000003+b.p[j];
    return h;
  }
};
void require(bool ok) {
  if (!ok) throw std::runtime_error("colour replay mismatch");
}

// The earliest available equal-length interval maximises the number
// of disjoint target blocks. A source can be read more than once.
struct Total {
  int hits=0, disjoint=0, next=0;
  void hit(int i) {
    ++hits;
    if (i>=next) {
      ++disjoint;
      next=i+length;
    }
  }
};

void compare(const Trace &t, const Trace &prev) {
  std::unordered_map<Block,int,Hash> first;
  std::unordered_set<Block,Hash> prior,aligned,own;
  first.reserve(sampleSize);
  prior.reserve(sampleSize);
  for (int i=0;i+length<=int(prev.size());++i) {
    prior.insert({prev.data()+i});
    if (i%length==0) aligned.insert({prev.data()+i});
  }
  int fixedExact=0,fixedPrior=0;
  int suffix=0;
  for (int i=sampleSize-1;i>=42 && t[i]==t[i-42];--i) ++suffix;
  Total repeated,neighbour,early;
  for(int i=0;i+length<=sampleSize;++i) {
    Block b{t.data()+i};
    if (i%length==0) {
      fixedExact+=!own.insert(b).second;
      fixedPrior+=aligned.count(b);
    }
    auto it=first.emplace(b,i);
    if (it.first->second+length<=i) {
      repeated.hit(i);
      if (i+length<=sampleSize-suffix) early.hit(i);
    }
    if (prior.count(b)) neighbour.hit(i);
  }
  std::cout<<','<<fixedExact<<','<<fixedPrior<<','<<repeated.hits<<','<<repeated.disjoint
    <<','<<neighbour.hits<<','<<neighbour.disjoint<<','<<suffix<<','<<early.disjoint
    <<'\n'<<std::flush;
}
}

int main() {
  std::vector<int16_t> colour(width*width,-2);
  std::vector<int> touched;
  std::array<Trace,3> prev;
  int n,tx,ty,th;
  int64_t end,clock;
  std::array<int64_t,3> start;
  while (std::cin>>n>>end>>clock>>tx>>ty>>th>>start[0]>>start[1]>>start[2]) {
    require(n>=7 && n<=689 && start[0]>0 && start[2]+sampleSize==end);
    int m=n-2,x=-1,y=-1,h=0,w=0;
    int64_t t=0;
    Trace trace;
    for(int64_t i=0;;++i) {
      require(x>=-width/2 && x+1<width/2 && y>=-width/2 && y+1<width/2);
      // Corners NE, NW, SW, SE. Advance left as h increases.
      int addr[4],value[4],score=4*n;
      for(int j=0;j<4;++j) {
        int k=(h+j)%4;
        int p=(y+width/2+north[k])*width+x+width/2+east[k];
        addr[j]=p;
        if (colour[p]==-2) {
          colour[p]=0;
          touched.push_back(p);
        }
        value[j]=colour[p];
        score=std::min(score,4*(m-value[j])+j);
      }
      if (w<3 && i>=start[w]) {
        require(value[3]==-1);
        uint32_t triple=0;
        for(int j=0;j<3;++j) {
          int c=value[j];
          int code=std::min(2*(m-c),2*(c+1)+1);
          require(code>=0 && code<n);
          triple=triple*1024+code;
        }
        trace.push_back(triple);
        if (trace.size()==sampleSize) {
          std::cout<<n<<','<<w<<','<<start[w];
          compare(trace,prev[w]);
          prev[w++].swap(trace);
          trace.clear();
        }
      }
      h=(h+score%4)%4;
      t+=score;
      if (i==end) {
        require(w==3 && x+east[h]==tx && y+north[h]==ty && (4-h)%4==th && t==clock);
        break;
      }
      for(int j=0;j<4;++j) {
        int c=value[j]+(score+3-j)/4;
        require(c>=-1 && c<=m);
        if(j==score%4) {
          require(c==m);
          c=-1;
        }
        colour[addr[j]]=int16_t(c);
      }
      x+=2*east[h]-1;
      y+=2*north[h]-1;
      h=(h+3)%4;
      ++t;
    }
    for(int p:touched) colour[p]=-2;
    touched.clear();
  }
  return std::cin.eof()?0:1;
}
