// Replay the positive heavy rows selected by the older-opening census.
// All visit counts and all support unions are local to one discovery gap.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

namespace {
constexpr int W=Walker::width,H=W/2;
enum Mask { Close=1, Open=2, Prior=4, Interval=8 };
struct Hit { int i,from,lap,prev,cell; };
struct Line { int sites=0,last=-1,prev=-1; std::vector<Hit> hits; };
struct Piece {
    int start=0,mask=0,gain=0,offers=0,q=0;
    int lightVisits=0,distinct=0,firstLight=-1,lastLight=-1,runs=0;
};
struct Span { int start,end,group; };
struct Group { int lap,h,q,early=0,empty=0; };

struct Run {
    Walker w;
    std::vector<int> prior=std::vector<int>(W*W,-1);
    std::vector<unsigned> reads=std::vector<unsigned>(W*W);
    std::vector<unsigned char> flags=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> keys,touched,path;
    std::vector<Piece> pieces;
    std::vector<Span> spans;
    std::vector<Group> groups;
    Clock begin=0;
    std::ofstream detail;

    void step(int lap) {
        int c=w.cell,phase=w.board[c],i=int(path.size());
        if(lap==int(pieces.size())) pieces.push_back({i});
        path.push_back(c);
        w.step();
        unsigned d=w.heading;
        int k=d%2?c%W:W+c/W;
        auto& v=reads[c];
        auto& l=lines[k];
        if(!v) {
            touched.push_back(c);
            if(!l.sites++) keys.push_back(k);
        }
        if(l.last!=lap) {l.prev=l.last; l.last=lap;}
        if((phase&1) && (v&7u)==4+d && k!=W+H-1) {
            bool out=(d<2)==(d%2?c%W>H:c/W>=H);
            check(prior[c]>=0 && l.prev>=0,"missing opening");
            l.hits.push_back({i,prior[c],lap,l.prev,out?c:-c});
        }
        prior[c]=i;
        v=(v&~7u)+8+((phase&1)?1:4+d);
    }
    bool light(int c) const {return (reads[c]>>3)<=32;}
    int pieceAt(int i) const {
        auto it=std::upper_bound(pieces.begin(),pieces.end(),i,
            [](int a,const Piece& p){return a<p.start;});
        return int(it-pieces.begin())-1;
    }
    void measure(int area,int sites,int s32,int expected) {
        int hTotal=0;
        for(int k:keys) {
            const auto& l=lines[k];
            const auto& a=l.hits;
            int d=l.sites/8;
            for(size_t i=0,e;i<a.size();i=e) {
                int j=a[i].lap,u=a[i].prev,p=0,q=0,h=0;
                for(e=i;e<a.size() && a[e].lap==j;++e) {
                    auto x=a[e];
                    if(x.cell<0) ++q;
                    else {
                        ++p;
                        if(x.from<pieces[u].start && !light(x.cell)) ++h;
                    }
                }
                if(!d && h>q) {
                    int id=int(groups.size());
                    groups.push_back({j,h,q});
                    auto& t=pieces[j];
                    t.gain+=h-q; t.offers+=h; t.q+=q; t.mask|=Close;
                    pieces[u].mask|=Prior;
                    hTotal+=h-q;
                    for(size_t z=i;z<e;++z) {
                        auto x=a[z];
                        if(x.cell<0 || x.from>=pieces[u].start || light(x.cell)) continue;
                        int b=pieceAt(x.from);
                        check(b<u && u<j && (j-b)%2==1,"wrong parity");
                        pieces[b].mask|=Open;
                        spans.push_back({x.from,x.i,id});
                    }
                }
                d=std::max(0,d+q-p);
            }
        }
        check(hTotal==expected && int(touched.size())==sites,"gain or footprint");
        int active=0,mixed=0,dark=0,partial=0,visits=0,distinct=0,runs=0,peak=0;
        for(size_t j=0;j<pieces.size();++j) {
            auto& t=pieces[j];
            if(!t.mask) continue;
            int end=j+1<pieces.size()?pieces[j+1].start:int(path.size());
            bool lastHeavy=false;
            for(int i=t.start;i<end;++i) {
                int c=path[i];
                if(!light(c)) {
                    t.runs+=!lastHeavy;
                    lastHeavy=true;
                } else {
                    lastHeavy=false;
                    if(t.firstLight<0) t.firstLight=i;
                    t.lastLight=i;
                    ++t.lightVisits;
                    if(prior[c]!=-int(j)-2) {++t.distinct; prior[c]=-int(j)-2;}
                    flags[c]|=t.mask;
                }
            }
            if(!t.gain) continue;
            ++active;
            if(!t.lightVisits) dark+=t.gain;
            else {mixed+=t.gain; visits+=t.lightVisits; distinct+=t.distinct; runs+=t.runs;}
            if(!j || j+1==pieces.size()) partial+=t.gain;
            peak=std::max(peak,t.gain);
            if(area==368482 || area==1434966 || area==1802580 || area==2538664 ||
               area==3355638 || area==5529350 || area==5909750)
                detail<<area<<','<<j<<','<<begin+t.start<<','<<begin+end<<','<<t.gain<<','
                      <<t.offers<<','<<t.q<<','<<t.lightVisits<<','<<t.distinct<<','<<t.runs<<'\n';
        }
        // A matching opening and closing have identical incoming poses.
        // The excursion includes the opening departure and excludes the closing one.
        std::sort(spans.begin(),spans.end(),[](auto x,auto y){return x.end<y.end;});
        int last=-1,inside=0,front=0,priorEnd=0,merged=0;
        for(auto span:spans) {
            auto& g=groups[span.group];
            auto& t=pieces[g.lap];
            g.early+=t.firstLight<0 || span.end<t.firstLight;
            front+=t.firstLight>=0 && span.end<t.firstLight;
            for(;priorEnd<span.end;++priorEnd) if(light(path[priorEnd])) last=priorEnd;
            if(last<span.start) ++g.empty;
        }
        std::sort(spans.begin(),spans.end(),[](auto x,auto y){return x.start<y.start;});
        int stop=-1;
        for(auto span:spans) {
            if(span.start>stop) ++merged;
            for(int i=std::max(stop,span.start);i<span.end;++i) if(light(path[i])) {
                flags[path[i]]|=Interval; ++inside;
            }
            stop=std::max(stop,span.end);
        }
        int earlyLo=0,earlyHi=0,emptyLo=0,emptyHi=0;
        for(auto g:groups) {
            earlyLo+=std::max(0,g.early-g.q);
            earlyHi+=std::min(g.early,g.h-g.q);
            emptyLo+=std::max(0,g.empty-g.q);
            emptyHi+=std::min(g.empty,g.h-g.q);
        }
        int total=0,close=0,open=0,edges=0,three=0,exc=0,any=0;
        for(int c:touched) {
            auto f=flags[c];
            total+=light(c);
            close+=(f&Close)!=0; open+=(f&Open)!=0; edges+=(f&(Close|Open))!=0;
            three+=(f&(Close|Open|Prior))!=0; exc+=(f&Interval)!=0; any+=f!=0;
            flags[c]=0; reads[c]=0; prior[c]=-1;
        }
        check(total==s32 && mixed+dark==expected && close<=distinct && distinct<=visits &&
            visits<=32LL*close && exc<=inside && inside<=32LL*exc,"light accounting");
        std::cout<<area<<','<<begin<<','<<w.time<<','<<sites<<','<<s32<<','<<hTotal
                 <<','<<groups.size()<<','<<spans.size()<<','<<active<<','<<partial<<','<<peak
                 <<','<<dark<<','<<mixed<<','<<visits<<','<<distinct<<','<<runs<<','<<close
                 <<','<<open<<','<<edges<<','<<three<<','<<exc<<','<<any<<','<<inside<<','<<merged
                 <<','<<earlyLo<<','<<earlyHi<<','<<emptyLo<<','<<emptyHi<<','<<front<<'\n';
        for(int k:keys) {
            auto& l=lines[k]; l.hits.clear(); l.sites=0; l.prev=l.last=-1;
        }
        keys.clear(); touched.clear(); path.clear(); pieces.clear(); spans.clear(); groups.clear();
    }
};
}
int main(int argc,char** argv) {
    check(argc==3,"heavy-access OLDER_CASES_CSV PIECES_CSV");
    std::ifstream file(argv[1]);
    std::string row;
    check(bool(std::getline(file,row)) && row.substr(0,12)=="area,closing","header");
    Run run;
    run.detail.exceptions(std::ios::failbit|std::ios::badbit);
    run.detail.open(argv[2]);
    run.detail<<"area,piece,opening,closing,H,offers,inward,light_visits,distinct_light,runs\n";
    std::cout<<"area,opening,closing,sites,sites32,H,groups,offers,active,partial,max_piece,"
               "dark,mixed,light_visits,distinct_sum,runs,close,open,both,three,excursion,union,"
               "interval_visits,merged,early_min,early_max,empty_min,empty_max,early_mixed\n";
    int n=0;
    while(std::getline(file,row)) {
        std::replace(row.begin(),row.end(),',',' ');
        std::istringstream in(row);
        unsigned m; Clock closing;
        int sites,s32,h=0,skip;
        check(bool(in>>m>>closing>>sites>>s32),"counts");
        for(int j=5;j<26;++j) check(bool(in>>skip),"missing columns");
        check(bool(in>>h),"missing heavy");
        if(!h) continue;
        auto& w=run.w;
        check(w.area<m && w.time<closing,"out of order");
        while(w.area<m) w.step();
        run.begin=w.time;
        check(w.time<closing && closing-w.time<1000000000,"gap guard");
        unsigned laps=w.laps;
        while(w.time<closing) {
            check(w.board[w.cell]!=0,"early discovery");
            run.step(int(w.laps-laps));
        }
        check(!w.board[w.cell],"wrong closing");
        run.measure(m,sites,s32,h);
        ++n;
    }
    check(file.eof() && bool(std::cout.flush()),"I/O");
    run.detail.close();
    std::cerr<<"positive="<<n<<" last_step="<<run.w.time<<'\n';
}
