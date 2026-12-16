// Independent check from a right-turn bit stream. As in check_supplier_laps,
// infer the offers from equal turns and lap parity. Recover all doubles
// on free laps using only the positions visited an odd number of times.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Num=std::int64_t;
constexpr int H=4096,W=2*H;
void require(bool ok) { if(!ok) throw std::runtime_error("single-site audit mismatch"); }
using Row=std::vector<Num>;
using Data=std::map<int,std::vector<Row>>;
Data table(std::string name,int cols) {
    std::ifstream f(name);
    std::string line;
    require(bool(std::getline(f,line)) && line.find("area,")==0);
    Data result;
    while(std::getline(f,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream in(line);
        Row row(cols);
        for(auto& x:row) require(bool(in>>x));
        result[int(row[0])].push_back(row);
    }
    require(f.eof() && !result.empty());
    return result;
}
int pos(int x,int y) {
    require(std::abs(x)<H-1 && std::abs(y)<H-1);
    return (H+y)*W+(H+x);
}
struct State {
    int n=0,lap=-1,at=-1;
    unsigned char turn=0,kind=0;
    bool taken=false;
};
struct Pair {
    int x,piece,prior,opening;
};
struct Line {
    int size=0,latest=-1,prior=-1;
    std::vector<Pair> hits;
};
struct Audit {
    std::vector<State> g=std::vector<State>(W*W);
    std::vector<Line> line=std::vector<Line>(2*W);
    std::vector<int> path,starts,touched;
    Num base=0;
    std::ofstream bins,detail;
    Audit(const char* dest,const char* example) {
        detail.exceptions(std::ios::badbit|std::ios::failbit);
        detail.open(example);
        detail<<"area,x,y,length,singles,size,miss,reach\n";
        bins.exceptions(std::ios::badbit|std::ios::failbit);
        bins.open(dest);
        bins<<"area,lo,free,supplier,centre,joint\n";
    }

    void read(std::istream& tape,const Row& pose) {
        base=pose[1]; int x=pose[3],y=pose[4],h=pose[5],bits=0;
        starts.push_back(0);
        path.reserve(pose[2]-base);
        for(int j=0;j<pose[2]-base;++j) {
            if(j%8==0) {bits=tape.get(); require(bits>=0);}
            int r=(bits&1)?1:3;bits>>=1;
            int z=pos(x,y),p=int(starts.size())-1;
            path.push_back(z);
            h=(h+r)%4;
            int k=h%2?H+x:W+H+y;
            Line& l=line[k]; State& a=g[z];
            if(!a.n++) {++l.size;touched.push_back(z);}
            if(l.latest!=p) {l.prior=l.latest;l.latest=p;}
            if(a.turn/4==r && k!=W+H-1) {
                bool same=(p-a.lap)%2!=0;
                require(same==(a.turn%4==h));
                if(same) {
                    bool out=h%2 ? (h==1? x>0:x<=0) : (h==0? y>=0:y< -1);
                    l.hits.push_back({out?z:-z,p,l.prior,a.lap});
                }
            }
            a.turn=4*r+h;a.lap=p;
            x+=(h==1)-(h==3); y+=(h==0)-(h==2);
            if(!x && !y && !h) starts.push_back(j+1);
        }
        require(!bits && x==pose[6] && y==pose[7] && h==pose[8]);
    }
    struct Best {
        int hits=0;
        std::array<int,3> cost={W,W,W};
        void record(int r) {
            ++hits;
            for(int& old:cost) if(old>r) std::swap(old,r);
        }
    };
    // In each length class a centre occurrence can miss a supplier
    // at most once per supplier-free lap. Count by destination before
    // clipping. A zero width selects dyadic classes.
    struct Marginals {
        std::vector<Num> misses;
        std::vector<std::pair<int,Num>> centres;
        std::map<Num,int> classes;
        int floor(int width) const {
            auto group=[width](Num code) -> Num {
                if(width<0) return code; // exact (length, single count)
                int length=int(code>>32);
                if(width) return length/width;
                int lo=1;
                while(lo<=length/2) lo*=2;
                return lo;
            };
            std::map<Num,int> skip;
            for(Num n:misses) ++skip[group(n)];
            int result=0;
            size_t i=0,j;
            while(i<centres.size()) {
                int z=centres[i].first,forced=0;
                while(i<centres.size() && centres[i].first==z) {
                    Num k=group(centres[i].second);
                    j=i+1;
                    while(j<centres.size() && centres[j].first==z && group(centres[j].second)==k) ++j;
                    forced+=std::max(0,int(j-i)-skip[k]);
                    i=j;
                }
                result+=std::min(3,forced);
            }
            return result;
        }
        // Remove all singleton classes before clipping, then reverse
        // this restriction. Neither subtotal is additive after clipping.
        void split(std::ostream& detail,int area) const {
            std::map<Num,int> skip;
            for(auto k:misses) ++skip[k];
            int alone=0,shared=0;
            size_t i=0;
            while(i<centres.size()) {
                int z=centres[i].first,one=0,many=0;
                while(i<centres.size() && centres[i].first==z) {
                    Num k=centres[i].second;
                    size_t j=i+1;
                    while(j<centres.size() && centres[j]==centres[i]) ++j;
                    int count=classes.at(k),lost=skip[k],reach=int(j-i);
                    require(reach<=count && lost<=count);
                    (count==1?one:many)+=std::max(0,reach-lost);
                    if(area==1098584 || area==3830724)
                        detail<<area<<','<<z%W-H<<','<<z/W-H<<','<<(k>>32)<<','<<(k&0xffffffffLL)
                            <<','<<count<<','<<lost<<','<<reach<<'\n';
                    i=j;
                }
                alone+=std::min(3,one);shared+=std::min(3,many);
            }
            std::cout<<','<<alone<<','<<shared;
        }
    };
    static int transpose(int z) { return z%W*W+z/W; }

    // In each row pair ranks (1,2), (3,4), ... . Every interior
    // position must be a double. Repeat on the transpose and take
    // the cheaper pair of endpoints independently for each site.
    void intervals(std::vector<int>& singles,bool vertical,int count) {
        if(vertical) for(int& z:singles) z=transpose(z);
        std::sort(singles.begin(),singles.end());
        require(singles.size()%2==0);
        for(size_t i=0;i<singles.size();i+=2) {
            int a=singles[i],b=singles[i+1];
            require(a/W==b/W && a<b);
            for(int k=a+1;k<b;++k) {
                auto& s=g[vertical?transpose(k):k];
                require(s.lap==2);
                --count;
                s.at=std::min(s.at,std::max(k-a,b-k));
            }
        }
        require(!count);
    }
    void check(const Row& scan,const Row& repeat,bool later) {
        require(scan[1]==base && scan[2]==base+Num(path.size()));
        int b[]={int(scan[later?6:5]),int(scan[later?7:6])};
        int home=pos(0,0);
        require(g[home].n>32);
        std::vector<int> stack{home};
        g[home].kind=1;
        while(!stack.empty()) {
            int x=stack.back();stack.pop_back();
            for(int d:{1,-1,W,-W}) if(!g[x+d].kind && g[x+d].n>32) {
                g[x+d].kind=1; stack.push_back(x+d);
            }
        }
        for(int layer:{2,3}) {
            int count=0;
            for(int x:touched) {
                if(g[x].n>32 || g[x].kind) continue;
                for(int d:{1,-1,W,-W}) if(g[x+d].kind==layer-1) {
                    g[x].kind=layer; ++count; break;
                }
            }
            require(count==b[layer-2]);
        }
        for(int x:touched) { g[x].turn=0; g[x].lap=0; }
        std::vector<int> block(starts.size()+1);
        int units=0;
        for(auto& l:line) {
            int score=0,peak=l.size/8;
            for(size_t i=0,j;i<l.hits.size();i=j) {
                int p=l.hits[i].piece,f=0,q=0;
                std::vector<Pair> older;
                for(j=i;j<l.hits.size() && l.hits[j].piece==p;++j) {
                    auto r=l.hits[j];
                    if(r.x<0) {++q;continue;}
                    ++f;
                    if(g[r.x].n>32 && r.opening<r.prior) older.push_back(r);
                }
                int h=int(older.size());
                if(score==peak && h>q) {
                    for(auto r:older) {
                        g[r.x].turn=1;
                        ++block[r.opening]; --block[p+1];
                    }
                    units+=h-q;
                }
                score+=f-q; peak=std::max(peak,score);
            }
            l=Line{};
        }
        require(units==scan[3]);
        std::map<int,Best> freq;
        Marginals marg;
        std::vector<int> singles,doubles;
        std::vector<std::pair<int,int>> targets;
        int u=0,active=0,free=0,source=0,near=0,joint=0;
        std::map<int,std::array<int,4>> lengths;
        Num singleCount=0,doubleCount=0;
        for(int p=0;p<int(starts.size());++p) {
            int stop=p+1<int(starts.size())?starts[p+1]:int(path.size());
            active+=block[p];
            if(active) {
                for(int t=starts[p];t<stop;++t) {
                    auto& s=g[path[t]];
                    if(s.n<=32 && !s.taken) {s.taken=true;++u;}
                }
                continue;
            }
            if(!p || p+1==int(starts.size())) continue;
            ++free;
            singles.clear();doubles.clear();targets.clear();
            for(int t=starts[p];t<stop;++t) {
                auto& s=g[path[t]];
                require(++s.lap<=2);
                if(s.lap==2) {s.at=W; doubles.push_back(path[t]);}
            }
            for(int t=starts[p];t<stop;++t) if(g[path[t]].lap==1) singles.push_back(path[t]);
            singleCount+=singles.size();doubleCount+=doubles.size();
            for(bool v:{false,true}) intervals(singles,v,int(doubles.size()));
            int best=W;
            for(int x:doubles) {
                auto& s=g[x];
                require(s.at<W);
                if(s.turn) best=std::min(best,s.at);
                if(s.kind==1 || s.kind==2) for(int d:{1,-1,W,-W})
                    if(g[x+d].kind==s.kind+1) targets.emplace_back(x+d,s.at);
            }
            for(int t=starts[p];t<stop;++t) g[path[t]].lap=0;
            source+=best<W; near+=!targets.empty();
            int lo=1;
            while(lo<=(stop-starts[p])/2) lo*=2;
            auto& group=lengths[lo];
            ++group[0]; group[1]+=best<W; group[2]+=!targets.empty();
            Num key=(Num(stop-starts[p])<<32)+Num(singles.size());
            if(best==W) marg.misses.push_back(key);
            ++marg.classes[key];
            if(targets.empty()) continue;
            if(best<W) {++group[3];++joint;}
            std::sort(targets.begin(),targets.end());
            int last=-1;
            for(auto [z,r]:targets) if(z!=last) {
                marg.centres.emplace_back(z,key);
                if(best<W) freq[z].record(std::max(best,r));
                last=z;
            }
        }
        require(u==scan[later?5:4] && active+block.back()==0);
        for(auto& [lo,ns]:lengths) {
            bins<<scan[0]<<','<<lo;
            for(int k:ns) bins<<','<<k;
            bins<<'\n';
        }
        int once=0,twice=0,total=0,credit=0;
        std::array<int,8> shortPair{};
        for(auto& [z,d]:freq) {
            require(d.hits<=g[z].n);
            total+=d.hits;once+=d.hits==1;twice+=d.hits==2;
            for(int r:d.cost) {
                credit+=r<W;
                for(int i=0;i<8;++i) shortPair[i]+=r<=i+1;
            }
        }
        require(credit==3*int(freq.size())-2*once-twice);
        Row actual={source,joint,Num(freq.size()),total,once,twice};
        if(later) {
            require(free==scan[10] && near==scan[12] && credit==scan[21]);
            require(actual==Row{scan[11],scan[13],scan[15],scan[14],scan[16],scan[17]});
        } else {
            require(actual==Row{repeat[2],repeat[3],repeat[4],repeat[5],repeat[8],repeat[9]});
        }
        std::cout<<scan[0]<<','<<units<<','<<u<<','<<b[0]+b[1]<<','<<free<<','<<singleCount
            <<','<<doubleCount<<','<<source<<','<<near<<','<<joint<<','<<total<<','<<freq.size()
            <<','<<once<<','<<twice<<','<<credit;
        for(int q:shortPair) std::cout<<','<<q;
        std::sort(marg.centres.begin(),marg.centres.end());
        int prev=0;
        for(int w:{0,1024,256,64,16,1,-1}) {
            int v=marg.floor(w);
            require(v<=credit && v>=prev);
            if(w) prev=v;
            std::cout<<','<<v;
        }
        int unique=0;
        for(auto entry:marg.classes) unique+=entry.second==1;
        std::cout<<','<<marg.classes.size()<<','<<unique;
        marg.split(detail,int(scan[0]));
        std::cout<<'\n';
        for(int x:touched) g[x]=State{};
        path.clear();starts.clear();touched.clear();
    }
};
}
int main(int argc,char** argv) {
    require(argc==5 || argc==6);
    std::string dir=argv[1];
    bool later=argc==5;
    auto poses=table(dir+"/poses.csv",9),scan=table(argv[2],later?28:24);
    auto repeat=later?Data{}:table(argv[5],13);
    std::ifstream tape(dir+"/turns.bin",std::ios::binary);
    Audit a(argv[3],argv[4]);
    std::cout<<"area,H,U,B2,free,singles,doubles,supplier,centre,joint,incidences,sites,once,twice,I3,"
               "r1,r2,r3,r4,r5,r6,r7,r8,dyadic,w1024,w256,w64,w16,exact,shape,classes,singletons,alone,shared\n";
    int n=0;
    for(auto& [m,group]:scan) {
        require(group.size()==1);
        auto& row=group.front();
        if(row[3]*row[3]<=row[later?5:4]) {require(later);continue;}
        require(poses.at(m).size()==1);
        a.read(tape,poses.at(m).front());
        a.check(row,later?Row{}:repeat.at(m).at(0),later);
        ++n;
    }
    a.bins.close();a.detail.close();
    require(n==int(poses.size()) && tape.get()==-1 && bool(std::cout.flush()));
}
