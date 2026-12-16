// Join the actual heavy candidates to every complete lap visiting them.
// Use only double reads to expose side neighbours. Do not use the turns
// on those reads to select destinations.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>

namespace {
constexpr int W=Walker::width, O=W/2;
struct CellInfo {
    int last=-1, n=0, lap=-1, stamp=-1;
    unsigned char mark=0, layer=0;
};
struct Hit { int x, piece, previous, at, first; };
struct Line {
    int size=0, last=-1, previous=-1;
    std::vector<Hit> pairs;
};
struct Row {
    int m,h,u,k,b,s,offers;
    Clock end;
};
struct Files {
    std::ofstream records, laps, sides, sources;
    explicit Files(std::string dir) {
        for(auto* f:{&records,&laps,&sides,&sources})
            f->exceptions(std::ios::failbit|std::ios::badbit);
        records.open(dir+"/records.csv"); laps.open(dir+"/laps.csv");
        sides.open(dir+"/sides.csv"); sources.open(dir+"/sources.csv");
        records<<"area,record,h,q,x,y,opening,contact,closing,from,to\n";
        laps<<"area,piece,start,stop,active,first,second\n";
        sides<<"area,piece,bx,by,read1,read2,layer,x,y,reads\n";
        sources<<"area,piece,x,y,t1,t2\n";
    }
    void close() {records.close();laps.close();sides.close();sources.close();}
};
struct Scan {
    Walker w;
    std::vector<CellInfo> g=std::vector<CellInfo>(W*W);
    std::vector<Line> lines=std::vector<Line>(W*2);
    std::vector<int> path,keys,seen,cuts,core,boundary;
    std::vector<bool> marked;
    std::map<int,std::vector<int>> suppliers;
    Clock begin=0;

    void read() {
        int j=int(path.size()),c=w.cell,s=w.board[c]&3;
        check(w.board[c]!=0,"unexpected discovery");
        if(j==0 || w.home()) cuts.push_back(j);
        int p=int(cuts.size())-1;
        path.push_back(c);
        w.step();
        int d=w.heading,k=d%2?c%W:W+c/W;
        auto& l=lines[k]; auto& v=g[c];
        if(!v.n++) {seen.push_back(c); if(!l.size++) keys.push_back(k);}
        if(l.last!=p) {l.previous=l.last; l.last=p;}
        if((s&1) && v.mark==4+d && k!=W+O-1) {
            bool out=(d<2)==(d%2?c%W>O:c/W>=O);
            check(l.previous>=0 && v.last>=0,"bad pair");
            l.pairs.push_back({out?c:-c,p,l.previous,j,v.last});
        }
        v.last=j;
        v.mark=(s&1)?1:4+d;
    }
    void candidates(Row r,Files& out) {
        int hsum=0,off=0,rec=0;
        marked.assign(cuts.size(),false);
        for(int k:keys) {
            auto& line=lines[k];
            auto& hits=line.pairs;
            int debt=line.size/8;
            for(size_t i=0,j;i<hits.size();i=j) {
                int p=hits[i].piece,u=hits[i].previous,f=0,q=0,h=0;
                auto older=[&](Hit a){return a.x>0 && g[a.x].n>32 && a.first<cuts[u];};
                for(j=i;j<hits.size() && hits[j].piece==p;++j) {
                    auto a=hits[j];
                    if(a.x>0) ++f; else ++q;
                    h+=older(a);
                }
                if(debt==0 && h>q) {
                    ++rec; hsum+=h-q; off+=h;
                    for(size_t t=i;t<j;++t) {
                        auto a=hits[t];
                        if(!older(a)) continue;
                        int b=int(std::upper_bound(cuts.begin(),cuts.end(),a.first)-cuts.begin())-1;
                        check(b<u && u<p && (p-b)%2==1,"older");
                        for(int l=b;l<=p;++l) marked[l]=true;
                        suppliers[a.x].clear();
                        out.records<<r.m<<','<<rec<<','<<h<<','<<q<<','<<a.x%W-O<<','<<a.x/W-O
                          <<','<<b<<','<<u<<','<<p<<','<<begin+a.first<<','<<begin+a.at<<'\n';
                    }
                }
                debt=std::max(0,debt+q-f);
            }
            line=Line{};
        }
        check(hsum==r.h && off==r.offers,"heavy mismatch");
    }
    void classify(Row r) {
        check(g[w.origin].n>32,"origin");
        core.push_back(w.origin);
        g[w.origin].layer=1;
        for(size_t i=0;i<core.size();++i) for(int d:w.delta) {
            int y=core[i]+d;
            if(g[y].layer || !g[y].n) continue;
            if(g[y].n>32) {g[y].layer=1; core.push_back(y);}
            else {g[y].layer=2;boundary.push_back(y);}
        }
        int second=0;
        for(int x:boundary) for(int d:w.delta) {
            auto& y=g[x+d];
            if(!y.layer && y.n && y.n<=32) {y.layer=3; ++second;}
        }
        check(int(core.size())==r.k && int(boundary.size())==r.b && second==r.s,"geometry");
    }
    void scan(Row r,Files& out) {
        check(w.area<unsigned(r.m),"order");
        while(w.area<unsigned(r.m)) w.step();
        begin=w.time;
        check(begin<r.end && r.end-begin<1000000000,"length");
        while(w.time<r.end) read();
        check(!w.board[w.cell],"end");
        classify(r); candidates(r,out);
        for(int c:seen) g[c].mark=suppliers.count(c);
        int fullB=0,fullS=0,markedB=0,markedS=0;
        struct Pair { int x,u,v; };
        std::vector<Pair> twice;
        std::map<int,int> used;
        int sourceLaps=0;
        for(int p=1;p+1<int(cuts.size());++p) {
            twice.clear(); used.clear();
            for(int j=cuts[p];j<cuts[p+1];++j) {
                int c=path[j]; auto& a=g[c];
                if(a.mark&1) suppliers[c].push_back(j);
                if(a.lap==p) {
                    if(a.layer==1 || a.layer==2) twice.push_back({c,a.last,j});
                }
                a.last=j;a.lap=p;
            }
            for(auto& [c,t]:suppliers) if(!t.empty()) {
                check(t.size()<=2,"supplier visits");
                out.sources<<r.m<<','<<p<<','<<c%W-O<<','<<c/W-O<<','<<begin+t[0]<<','
                  <<(t.size()==2?begin+t[1]:0)<<'\n';
                used[c]=int(t.size()); t.clear();
            }
            int a=0,b=0;
            for(auto [x,u,v]:twice) {
                check(u>0 && v+1<int(path.size()),"partial read");
                for(int d:w.delta) {
                    int z=x+d;
                    check(path[u-1]==z || path[u+1]==z || path[v-1]==z || path[v+1]==z,"missing port");
                    auto& s=g[z];
                    if(s.layer!=g[x].layer+1) continue;
                    if(s.stamp==p) continue;
                    s.stamp=p;
                    if(!(s.mark&2)) {
                        if(s.layer==2) ++fullB; else ++fullS;
                        s.mark|=2;
                    }
                    if(marked[p] && !(s.mark&4)) {
                        if(s.layer==2) ++markedB; else ++markedS;
                        s.mark|=4;
                    }
                    if(used.empty()) continue;
                    if(s.layer==2) ++a; else ++b;
                    out.sides<<r.m<<','<<p<<','<<x%W-O<<','<<x/W-O<<','<<begin+u<<','<<begin+v
                       <<','<<int(s.layer)-1<<','<<z%W-O<<','<<z/W-O<<','<<s.n<<'\n';
                }
            }
            if(used.empty()) continue;
            ++sourceLaps;
            out.laps<<r.m<<','<<p<<','<<begin+cuts[p]<<','<<begin+cuts[p+1]<<','<<marked[p]
                    <<','<<a<<','<<b<<'\n';
        }
        std::cout<<r.m<<','<<begin<<','<<r.end<<','<<r.h<<','<<r.u<<','<<r.b<<','<<r.s
                 <<','<<r.offers<<','<<suppliers.size()<<','<<cuts.size()-2<<','<<sourceLaps
                 <<','<<fullB<<','<<fullS<<','<<markedB<<','<<markedS<<'\n';
        for(int c:seen) g[c]=CellInfo{};
        seen.clear();keys.clear();cuts.clear();suppliers.clear();path.clear();core.clear();boundary.clear();
    }
};
}
int main(int argc,char** argv) {
    check(argc==3,"supplier_laps HEAVY_CSV DIR");
    Scan s;
    Files out(argv[2]);
    std::ifstream file(argv[1]);
    std::string row;
    check(bool(std::getline(file,row)) && row.find("area,closing,sites32,H,offers")==0,"header");
    std::cout<<"area,opening,closing,H,U,B,S,offers,suppliers,full,source_laps,all_B,all_S,active_B,active_S\n";
    int n=0;
    while(std::getline(file,row)) {
        std::replace(row.begin(),row.end(),',',' ');
        std::istringstream line(row);
        Row r; int skip;
        check(bool(line>>r.m>>r.end>>skip>>r.h>>r.offers>>skip>>skip>>skip>>skip>>skip
                 >>skip>>r.u>>skip>>r.k>>r.b>>skip>>r.s),"row");
        if(r.h*r.h<=r.u) continue;
        s.scan(r,out); ++n;
    }
    check(n==719 && file.eof() && bool(std::cout.flush()),"completion");
    out.close();
    std::cerr<<"gaps="<<n<<" last_clock="<<s.w.time<<'\n';
}
