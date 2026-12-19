// A measurement, never an input to Lean. Use distances exactly as read
// at the four corners in departure order, with no hash-only matches.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
constexpr int side=8192, mid=side/2, windowSize=65536;
constexpr int dirs[]={side,1,-side,-1};
struct Event {
  uint32_t values;
  uint32_t pattern;
  int winner;
};

static void require(bool ok) {
  if (!ok) throw runtime_error("invalid survey trace");
}

// Preserve a small distance or the small deficit from reset. This is
// a template for testing interpolation, not a proof of equality.
static int symbol(int n, int d) {
  return 2*d < n ? 2*d : 2*(n-1-d)+1;
}
template<int k>
static void report(const vector<Event>& events, const vector<Event>& prev) {
  using Block=array<uint32_t,k>;
  vector<Block> exact, local, other;
  vector<uint64_t> paths, priorPaths;
  for(int i=0;i<windowSize;i+=k) {
    Block a{},b{},c{};
    uint64_t p=0,q=0;
    for (int j=0;j<k;++j) {
      a[j]=events[i+j].values;
      b[j]=events[i+j].pattern;
      p=4*p+events[i+j].winner;
      if (!prev.empty()) {
        c[j]=prev[i+j].pattern;
        q=4*q+prev[i+j].winner;
      }
    }
    exact.push_back(a);
    local.push_back(b);
    paths.push_back(p);
    if (!prev.empty()) {
      other.push_back(c);
      priorPaths.push_back(q);
    }
  }
  auto repeats=[](auto &v) {
    sort(v.begin(),v.end());
    return v.end()-unique(v.begin(),v.end());
  };
  auto overlaps=[](auto &v,auto &previous) {
    sort(previous.begin(),previous.end());
    return count_if(v.begin(),v.end(),[&](auto &e){
      return binary_search(previous.begin(),previous.end(),e);
    });
  };
  // overlaps counts occurrences in this sample, including repeats.
  cout<<','<<repeats(exact)<<','<<overlaps(local,other)<<','
      <<overlaps(paths,priorPaths)<<','<<repeats(paths);
}

int main() {
  vector<uint16_t> grid(side*side);
  vector<int> seen;
  array<vector<Event>,3> last;
  int n,px,py,ph;
  int64_t split,end,clock;
  while(cin>>n>>split>>end>>clock>>px>>py>>ph) {
    require(n>=7 && n<690 && end-split>=3*windowSize);
    const int m=n-2;
    int pos=mid*side+mid,h=0;
    int64_t time=0;
    int window=0;
    array<int64_t,3> starts{split,(split+end-windowSize)/2,end-windowSize};
    vector<Event> events;
    for(int64_t i=0;;++i) {
      int x=pos%side, y=pos/side;
      require(0<x && x<side-1 && 0<y && y<side-1);
      int a=pos+dirs[(h+3)&3], b=a-dirs[h];
      int address[4]={pos,a,b,pos-dirs[h]};
      // Store 1 + distance, using zero for an unallocated cell.
      int r[4],w=0;
      for(int j=0;j<4;++j) {
        auto &d=grid[address[j]];
        if (d==0) {
          d=m+1;
          seen.push_back(address[j]);
        }
        r[j]=d-1;
        if (r[j]<r[w]) w=j;
      }
      require((i==0 || r[3]==m+1) && w<3);
      if (window<3 && i>=starts[window]) {
        events.push_back({uint32_t(r[0]|r[1]<<10|r[2]<<20),
          uint32_t(symbol(n,r[0])|symbol(n,r[1])<<10|symbol(n,r[2])<<20),w});
        if (events.size()==windowSize) {
          cout<<n<<','<<window<<','<<starts[window];
          report<1>(events,last[window]);
          report<4>(events,last[window]);
          report<16>(events,last[window]);
          report<32>(events,last[window]);
          cout<<'\n'<<flush;
          last[window++].swap(events);
          events.clear();
        }
      }
      int q=r[w];
      time+=4*q+w;
      h=(h+4-w)&3;
      if (i==end) {
        require(window==3 && time==clock && address[w]==(py+mid)*side+px+mid && h==ph);
        break;
      }
      for(int j=0;j<4;++j) grid[address[j]]-=q+(j<w);
      grid[address[w]]=m+2;
      h=(h+1)&3;
      pos=address[w]+dirs[h];
      ++time;
    }
    for(int p:seen) grid[p]=0;
    seen.clear();
  }
  return cin.eof()?0:1;
}
