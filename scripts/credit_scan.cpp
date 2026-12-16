// Three-credit census. Restore a published anchor or run from blank.
// Counts, pairs, contact times and the light-site union restart in each gap.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width, M=W/2;
struct Window { unsigned area; Clock a,b; int h,light,first,second; };
struct Hit { int from,cell,lap,prior; };
struct Line { int last=-1,prev=-1,sites=0; std::vector<Hit> hits; };
struct Node {
    int count=0,last=-1;
    unsigned char layer=0,code=0;
    bool supplier=false,used=false;
};
struct Credits {
    int all=0,open=0,touch=0,eligible=0,odd=0,full=0;
};
struct Scan {
    Walker w;
    std::vector<Node> g=std::vector<Node>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> path,pieces,keys,touched,core,front,outer;
    std::vector<int> active;
    std::vector<Credits> counts;

    void load(const char* name) {
        if(std::string(name)=="blank") return;
        std::ifstream in(name,std::ios::binary);
        int x,y,width;
        std::string word;
        check(bool(in>>word>>w.time>>w.area>>x>>y>>w.heading>>w.laps>>width),"anchor");
        check(width==W && word=="LLRR" && in.get()=='\n',"header");
        w.cell=w.origin+x+y*W;
        in.read(reinterpret_cast<char*>(w.board.data()),W*W);
        check(in.gcount()==W*W && in.get()==-1 && !w.board[w.cell],"board");
    }

    // Only the four phases and pose are invertible. The retrospectively
    // reconstructed interval therefore uses supplied discovery times.
    void back(Clock start) {
        while(w.time>start) {
            w.laps-=w.home();
            w.cell-=w.delta[w.heading];
            auto& v=w.board[w.cell];
            check(v>=4 && v<=7,"reverse border");
            v=4|((v+3)&3);
            w.heading=(w.heading+((v&2)?3:1))&3;
            --w.time;
        }
    }
    void step() {
        int c=w.cell,i=int(path.size()),s=w.board[c]&3;
        check(w.board[c]!=0,"early discovery");
        if(!i || w.home()) pieces.push_back(i);
        path.push_back(c);
        int p=int(pieces.size())-1;
        w.step();
        int d=w.heading,k=d%2?c%W:W+c/W;
        Node& x=g[c]; Line& l=lines[k];
        if(!x.count++) {touched.push_back(c); if(!l.sites++) keys.push_back(k);}
        if(l.last!=p) {l.prev=l.last;l.last=p;}
        if((s&1) && x.code==4+d && k!=W+M-1) {
            bool out=(d<2)==(d%2?c%W>M:c/W>=M);
            check(l.prev>=0 && x.last>=0,"pair");
            l.hits.push_back({x.last,out?c:-c,p,l.prev});
        }
        x.last=i;
        x.code=s&1?1:4+d;
    }

    int identify(int expected) {
        active.assign(pieces.size()+1,0);
        int hsum=0,n=0;
        for(int k:keys) {
            Line& l=lines[k];
            int debt=l.sites/8;
            const auto& hits=l.hits;
            for(size_t i=0,j;i<hits.size();i=j) {
                int p=hits[i].lap,q=0,f=0,h=0;
                auto older=[&](Hit r) {
                    return r.cell>0 && r.from<pieces[r.prior] && g[r.cell].count>32;
                };
                for(j=i;j<hits.size() && hits[j].lap==p;++j) {
                    if(hits[j].cell>0) ++f; else ++q;
                    h+=older(hits[j]);
                }
                if(!debt && h>q) {
                    hsum+=h-q;
                    for(size_t t=i;t<j;++t) if(older(hits[t])) {
                        auto hit=hits[t];
                        int b=int(std::upper_bound(pieces.begin(),pieces.end(),hit.from)-pieces.begin())-1;
                        check(b<hit.prior && hit.prior<p && (p-b)%2,"contact");
                        ++active[b]; --active[p+1];
                        auto& v=g[hit.cell];
                        if(!v.supplier) {v.supplier=true;++n;}
                    }
                }
                debt=std::max(0,debt+q-f);
            }
            l=Line{};
        }
        check(hsum==expected,"heavy cost");
        for(size_t i=1;i<active.size();++i) active[i]+=active[i-1];
        check(!active.back(),"unclosed windows");
        return n;
    }

    void geometry(const Window& r) {
        check(g[w.origin].count>32,"origin");
        g[w.origin].layer=1;
        core.push_back(w.origin);
        for(size_t i=0;i<core.size();++i) for(int d:w.delta) {
            int y=core[i]+d;
            Node& v=g[y];
            if(v.layer || !v.count) continue;
            if(v.count>32) {v.layer=1;core.push_back(y);}
            else {v.layer=2;front.push_back(y);}
        }
        for(int c:front) for(int d:w.delta) {
            int y=c+d;
            Node& v=g[y];
            if(!v.layer && v.count && v.count<=32) {v.layer=3;outer.push_back(y);}
        }
        check(int(front.size())==r.first && int(outer.size())==r.second,"rings");
        counts.assign(front.size()+outer.size(),{});
        for(int c:touched) g[c].last=-1;
        int index=0;
        for(int c:front) g[c].last=-2-index++;
        for(int c:outer) g[c].last=-2-index++;
    }

    void gap(const Window& r,bool reverse) {
        check(w.time<r.a && r.a<r.b && r.b-r.a<1000000000,"window");
        w.runTo(r.a-1);
        if(!reverse) check(w.area+1==r.area && !w.board[w.cell],"start discovery");
        w.step();
        int base=w.laps;
        while(w.time<r.b) step();
        if(!reverse) check(!w.board[w.cell],"end discovery");
        int offered=identify(r.h);
        geometry(r);
        int u=0,light=0;
        for(int c:touched) light+=g[c].count<=32;
        check(light==r.light,"light pool");
        std::vector<int> targets;
        std::vector<int> last(counts.size(),-1);
        int free=0,twins=0,exposed=0,near=0,any=0,both=0,inc=0,eligibleInc=0;
        for(int p=0;p<int(pieces.size());++p) {
            auto first=pieces[p];
            bool whole=p && p+1<int(pieces.size());
            int end=p+1<int(pieces.size())?pieces[p+1]:int(path.size());
            bool one=false,two=false;
            targets.clear();
            for(int t=first;t<end;++t) {
                int c=path[t];Node& v=g[c];
                if(active[p] && v.count<=32 && !v.used) {v.used=true; ++u;}
                if(!whole) continue;
                if(v.supplier) one=true;
                if(v.layer==3 || (!v.layer && !v.supplier)) continue;
                // Keep ring indices in the light nodes' last fields. A
                // separate array remembers the last lap at those nodes.
                int& prev=v.layer==2 ? last[-2-v.last] : v.last;
                if(prev!=p) {prev=p;continue;}
                if(v.supplier) two=true;
                if(v.layer!=1 && v.layer!=2) continue;
                for(int d:w.delta) {
                    auto& z=g[c+d];
                    if(z.layer==v.layer+1) targets.push_back(-2-z.last);
                }
            }
            if(!whole) continue;
            std::sort(targets.begin(),targets.end());
            targets.erase(std::unique(targets.begin(),targets.end()),targets.end());
            if(!targets.empty()) ++any;
            if(two && !targets.empty()) ++both;
            if(!active[p]) {
                ++free; twins+=two; near+=!targets.empty(); exposed+=two && !targets.empty();
            }
            for(int z:targets) {
                Credits& h=counts[z];
                ++h.all;
                if(two) {++inc; ++h.full;}
                if(!active[p]) {
                    ++h.open;
                    h.touch+=one;
                    if(two) {++h.eligible; ++eligibleInc; h.odd+=(base+p)%2;}
                }
            }
        }
        int withActive=0,raw=0,open=0,pass=0,i3=0,sites=0,once=0,twice=0,odd=0,even=0;
        for(auto f:counts) {
            withActive+=std::min(3,f.full);
            raw+=std::min(3,f.all);open+=std::min(3,f.open);pass+=std::min(3,f.touch);
            i3+=std::min(3,f.eligible);
            sites+=f.eligible>0;once+=f.eligible==1;twice+=f.eligible==2;
            odd+=std::min(3,f.odd);even+=std::min(3,f.eligible-f.odd);
        }
        std::cout<<r.area<<','<<r.a<<','<<r.b<<','<<r.h<<','<<light<<','<<u<<','<<front.size()
            <<','<<outer.size()<<','<<offered<<','<<pieces.size()-2<<','<<free<<','<<twins
            <<','<<near<<','<<exposed<<','<<eligibleInc<<','<<sites<<','<<once<<','<<twice
            <<','<<raw<<','<<open<<','<<pass<<','<<i3<<','<<odd<<','<<even<<','<<any<<','<<both<<','<<inc<<','<<withActive<<'\n';
        for(int c:touched) g[c]=Node{};
        touched.clear();pieces.clear();path.clear();core.clear();front.clear();outer.clear();keys.clear();
    }
};
}
int main(int argc,char** argv) {
    check(argc==3,"credit_scan ANCHOR_OR_blank WINDOWS");
    Scan run; run.load(argv[1]);
    std::ifstream f(argv[2]); Window r;
    std::cout<<"area,opening,closing,H,light,U,B,S,suppliers,full,free,double_laps,centre_laps,joint_laps,"
               "incidences,sites,once,twice,raw,open,touch,I3,odd,even,all_centre,all_joint,all_incidences,inclusive\n";
    int n=0; bool reverse=false; const Walker saved=run.w;
    while(f>>r.area>>r.a>>r.b>>r.h>>r.light>>r.first>>r.second) {
        if(!n && run.w.time>=r.a) {
            reverse=true;
            run.back(r.a-1);
        }
        run.gap(r,reverse);
        if(++n%50==0) std::cout.flush();
    }
    check(n>0 && f.eof() && bool(std::cout.flush()),"inputs");
    if(reverse) {
        run.w.runTo(saved.time);
        check(run.w.heading==saved.heading && run.w.cell==saved.cell && run.w.laps==saved.laps &&
              run.w.board==saved.board,"round trip");
    }
    std::cerr<<"checked "<<n<<" gaps through "<<r.b<<" reverse="<<reverse<<'\n';
}
