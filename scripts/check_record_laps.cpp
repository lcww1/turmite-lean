// Direction-only audit. Infer aligned pairs from equal consecutive
// turns and exits at the site. Replay the five earlier witness gaps.
#include <algorithm>
#include <deque>
#include <map>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int H=4096,W=H*2;
using Clock=std::uint64_t;
void require(bool ok) { if(!ok) throw std::runtime_error("record mismatch"); }

struct Match { int lap,cell,opened; };
struct Line { int sites=0; std::vector<Match> hits; };
struct Site { int lap=-1,prior=-1; unsigned char code=0; };
struct Piece { int touches=0,gain=0,lines=0,above=0,out=0,in=0,debt=0; Clock begin=0; };
struct Details { int lap,k,tol,before,bar,out,in,net,gain,novel,next; };
// Keep the largest earlier score among the last w boundaries. We
// also test using only boundaries immediately preceding nonzero changes.
constexpr std::array widths{1,4,16,64,256,1024,4096,16384,65536};
struct Window {
    std::deque<std::pair<int,int>> queue;
    int step(int tick,int width,int tolerance,int start,int value) {
        while(!queue.empty() && queue.front().first<=tick-width) queue.pop_front();
        while(!queue.empty() && queue.back().second<=start) queue.pop_back();
        queue.emplace_back(tick,start);
        return std::max(0,value-std::max(tolerance,queue.front().second));
    }
};
struct Audit {
    std::vector<Site> last=std::vector<Site>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<Piece> pieces{Piece{}};
    // Outward raw vertical departures on the non-gate rows.
    std::vector<std::vector<std::pair<int,int>>> flux =
        std::vector<std::vector<std::pair<int,int>>>(W);
    Clock time;
    int x,y,h,r=0,sites=0;
    Audit(int x0,int y0,int h0,Clock a):time(a),x(x0),y(y0),h(h0) {pieces[0].begin=a;}
    void read(int d) {
        require(0<=d && d<4 && std::abs(x)<H && std::abs(y)<H);
        int turn=(d-h+4)%4,cell=(H+y)*W+H+x;
        require(turn%2==1);
        int k=d%2?H+x:W+H+y;
        auto& l=lines[k];
        auto& prev=last[cell];
        if(!prev.code) {++sites; ++l.sites; ++pieces.back().touches;}
        bool inward=d%2 ? (d==1?x<=0:x>0) : (d==0?y< -1:y>=0);
        if(d%2==0 && y!=-1) {
            auto& series=flux[y+H];
            if(series.empty() || series.back().first!=r) series.emplace_back(r,0);
            series.back().second+=inward?-1:1;
        }
        if(prev.code==turn*4+d && k!=W+H-1) {
            require(prev.lap<r && (r-prev.lap)%2==1);
            l.hits.push_back({r,inward?-cell:cell,prev.lap});
        }
        prev.code=turn*4+d; prev.lap=r;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        ++time;
        if(x==0 && y==0 && h==0) {++r; pieces.emplace_back(); pieces.back().begin=time;}
    }
    void compare_rows(int area,const std::vector<Details>& rows,std::ostream& pairs) const {
        std::map<std::pair<int,int>,Details> index;
        for(auto v:rows) if(v.k>=W && v.lap>0 && v.lap<r)
            index.emplace(std::make_pair(v.lap,v.k-W-H),v);
        auto drift=[&](int y,int lap) {
            const auto& seq=flux[y+H];
            auto it=std::lower_bound(seq.begin(),seq.end(),lap,
                [](const auto& a,int i){return a.first<i;});
            return it!=seq.end() && it->first==lap?it->second:0;
        };
        // Both orientations are queried to catch a missing partner too.
        int checked=0;
        for(int y=-H;y<H;++y) {
            if(y==0 || y==-1) continue;
            for(auto [lap,value]:flux[y+H])
                if(lap>0 && lap<r) {
                    require(drift(-1-y,lap)==value);
                    checked+=value!=0;
                }
        }
        if(area==2538664) require(checked>0);
        for(const auto& [key,v]:index) {
            auto [lap,y]=key;
            if(y<=0) continue;
            auto it=index.find({lap,-1-y});
            if(it==index.end()) continue;
            const auto& other=it->second;
            int common=drift(y,lap);
            pairs<<area<<','<<lap<<','<<y<<','<<-1-y<<','<<common;
            for(auto a:{v,other}) {
                int deficit=a.bar-a.before,tail=2*(a.out-a.in)-common;
                require(common+tail-2*deficit==2*a.gain);
                pairs<<','<<deficit<<','<<tail<<','<<a.gain;
            }
            pairs<<'\n';
        }
    }
    void report(int area,std::ostream& windows,std::ostream& pairs,const std::string& dir="") {
        std::array<std::int64_t,widths.size()> recent{},changes{};
        std::vector<Details> rows;
        int total=0,contributors=0,atHigh=0,opposing=0,deficit=0,sources=0,reused=0,allOld=0;
        int next=0,partial=0,quiet=0;
        for(int k=0;k<2*W;++k) {
            const auto& l=lines[k];
            if(l.hits.empty()) continue;
            std::array<Window,widths.size()> full,compressed;
            int b=l.sites/8,tick=0;
            int value=0,high=b;
            for(size_t j=0,e;j<l.hits.size();j=e) {
                int i=l.hits[j].lap,plus=0,minus=0;
                for(e=j;e<l.hits.size() && l.hits[e].lap==i;++e) {
                    if(l.hits[e].cell<0) ++minus; else ++plus;
                }
                int start=value;
                value+=plus-minus;
                if(value!=start) {
                    for(size_t w=0;w<widths.size();++w) {
                        recent[w]+=full[w].step(i,widths[w],b,start,value);
                        changes[w]+=compressed[w].step(tick,widths[w],b,start,value);
                    }
                    ++tick;
                }
                if(value<=high) continue;
                int gain=value-high,debt=high-start,novel=0,consecutive=0;
                for(size_t v=j;v<e;++v) {
                    auto a=l.hits[v];
                    if(a.cell<0) continue;
                    auto& prev=last[a.cell].prior;
                    if(prev<0) ++novel;
                    else require(prev<a.opened && a.opened<i);
                    prev=i;
                    consecutive+=i==a.opened+1;
                }
                rows.push_back({i,k,b,start,high,plus,minus,value,gain,novel,consecutive});
                auto& w=pieces[i];
                w.gain+=gain; ++w.lines;
                if(!debt) w.above+=gain;
                w.out+=plus; w.in+=minus; w.debt+=debt;
                next+=consecutive; sources+=novel;
                reused+=std::max(0,gain-novel);
                if(!novel) allOld+=gain;
                high=value;
            }
        }
        compare_rows(area,rows,pairs);
        std::ofstream lapFile;
        if(!dir.empty()) {
            lapFile.exceptions(std::ios::failbit|std::ios::badbit);
            lapFile.open(dir+"/record_pieces.csv");
            lapFile<<"piece,opening,closing,lines,outward,inward,debt,gain,at_high_gain,new_sites\n";
            std::sort(rows.begin(),rows.end(),[](const Details& a,const Details& b) {
                return a.lap==b.lap?a.k<b.k:a.lap<b.lap;
            });
            std::ofstream details;
            details.exceptions(std::ios::failbit|std::ios::badbit);
            details.open(dir+"/record_lines.csv");
            details<<"piece,axis,coordinate,tolerance,entry,threshold,outward,inward,exit,gain,new_sources,next_lap\n";
            for(auto v:rows)
                details<<v.lap<<','<<(v.k<W?'x':'y')<<','<<v.k%W-H<<','<<v.tol<<','<<v.before
                       <<','<<v.bar<<','<<v.out<<','<<v.in<<','<<v.net<<','<<v.gain<<','<<v.novel
                       <<','<<v.next<<'\n';
            details.close();
        }
        for(int i=0;i<=r;++i) {
            auto p=pieces[i];
            if(!p.gain) continue;
            ++contributors; total+=p.gain;
            atHigh+=p.above; opposing+=p.in; deficit+=p.debt;
            partial+=i==0 || i==r;
            quiet+=p.touches==0;
            if(!dir.empty()) lapFile<<i<<','<<p.begin<<','<<(i==r?time:pieces[i+1].begin)
                <<','<<p.lines<<','<<p.out<<','<<p.in<<','<<p.debt<<','<<p.gain<<','<<p.above
                <<','<<p.touches<<'\n';
        }
        if(!dir.empty()) lapFile.close();
        windows<<area<<','<<total;
        for(auto series:{recent,changes}) {
            std::int64_t previous=series[0];
            for(auto n:series) { require(total<=n && n<=previous); previous=n; windows<<','<<n; }
        }
        windows<<'\n';
        std::cout<<area<<','<<sites<<','<<r<<','<<contributors<<','<<rows.size()<<','<<total<<','
                 <<atHigh<<','<<opposing<<','<<deficit<<','<<sources<<','<<reused<<','<<allOld
                 <<','<<next<<','<<partial<<','<<quiet<<'\n';
    }
};
// A fifth case outside the archived tapes. Find it by area alone on
// an independently initialized board, using the positive-y-down layout.
void stress(std::ostream& windows,std::ostream& pairs) {
    constexpr int target=1434966;
    std::vector<unsigned char> board(W*W);
    constexpr int jump[4]={-W,1,W,-1};
    int c=W*H+H,h=0,m=0;
    for(Clock j=0;;++j) {
        require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
        auto& s=board[c];
        if(!s) {++m; s=1;}
        h=(h+(s<3?3:1))%4;
        s=s%4+1;
        c+=jump[h];
        if(m!=target) continue;
        require(j+1==9340743729ULL);
        Audit a(c%W-H,H-c/W,h,j+1);
        while(board[c]) {
            require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
            auto& v=board[c];
            h=(h+(v<3?3:1))%4;
            a.read(h);
            v=v%4+1;
            c+=jump[h];
            ++j;
        }
        require(j+1==9346843321ULL);
        a.report(m,windows,pairs);
        return;
    }
}
}
int main(int argc,char** argv) {
    require(argc==3);
    std::string dir=argv[1];
    std::ifstream file(dir+"/windows.txt");
    std::ofstream pairs;
    pairs.exceptions(std::ios::failbit|std::ios::badbit);
    pairs.open(std::string(argv[2])+"/record_mirrors.csv");
    pairs<<"area,piece,upper,lower,raw,upper_deficit,upper_correction,upper_gain,"
            "lower_deficit,lower_correction,lower_gain\n";
    std::ofstream windows;
    windows.exceptions(std::ios::failbit|std::ios::badbit);
    windows.open(std::string(argv[2])+"/record_windows.csv");
    windows<<"area,L";
    for(auto tag:{"laps","changes"}) for(int w:widths) windows<<','<<tag<<w;
    windows<<'\n';
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,sites,returns,pieces,events,L,at_high_gain,inward,debt,sources,reused_gain,"
                 "all_old_gain,next_lap,partial_pieces,no_new\n";
    while(file>>key>>a>>b>>m>>x>>y>>h) {
        std::ifstream tape(dir+"/"+std::to_string(key)+".bin",std::ios::binary);
        Audit check(x,y,h,a);
        for(Clock j=a;j<b;j++) check.read(tape.get());
        require(tape.get()==-1);
        check.report(m,windows,pairs,m==2538664?argv[2]:"");
        ++n;
    }
    require(n==4);
    std::cout.flush();
    stress(windows,pairs);
    pairs.close();
    windows.close();
    require(bool(std::cout.flush()));
}
