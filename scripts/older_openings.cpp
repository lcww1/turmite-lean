// Older outward matches supplying positive V. Keep the physical clock of
// each offer and the number of distinct gap sites at its closing departure.
#include <fstream>
#include <numeric>
#include "alignment_walker.hpp"
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,H=W/2;
struct Hit { int lap,code,opened,prev,seen; }; // signed cell index, + for outward
struct Line { int sites=0,last=-1,prev=-1; std::vector<Hit> hits; };

// One left vertex for each requested unit. Its neighbours are all
// eligible sites on that record. At most one unit per site in a gap.
struct Demand { int need; std::vector<int> sites; };
struct Matching {
    std::vector<const Demand*> requests;
    std::vector<int> owner,seen;
    int epoch=0;
    bool augment(int i) {
        for(int c:requests[i]->sites) {
            if(seen[c]==epoch) continue;
            seen[c]=epoch;
            if(owner[c]<0 || augment(owner[c])) { owner[c]=i; return true; }
        }
        return false;
    }
    int solve(const std::vector<Demand>& demands,int count) {
        owner.assign(count,-1); seen.assign(count,0);
        int m=0;
        for(const auto& d:demands) for(int i=0;i<d.need;++i) {
            requests.push_back(&d);
            ++epoch;
            if(augment(int(requests.size())-1)) ++m;
        }
        return m;
    }
};
struct Run {
    std::vector<int> prior=std::vector<int>(W*W,-1);
    std::ofstream detail;
    Walker w;
    Clock start=0;
    unsigned first=0,skipped=0,measured=0;
    std::vector<unsigned> reads=std::vector<unsigned>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> touched,keys;
    void step() {
        const int c=w.cell,phase=w.board[c],lap=int(w.laps-first);
        w.step();
        unsigned d=w.heading;
        int k=d%2 ? c%W : W+c/W;
        auto& v=reads[c];
        if(!v) {
            touched.push_back(c);
            if(!lines[k].sites++) keys.push_back(k);
        }
        bool outward=(d<2)==(d%2 ? c%W>H : c/W>=H);
        auto& l=lines[k];
        if(l.last!=lap) { l.prev=l.last; l.last=lap; }
        if((phase&1) && (v&7u)==4+d && k!=W+H-1) {
            int a=prior[c];
            check(a>=0 && a<lap && (lap-a)%2==1,"opening parity");
            l.hits.push_back({lap,outward ? c : -c,a,l.prev,int(touched.size())});
        }
        prior[c]=lap;
        v=(v&~7u)+8+((phase&1)?1:4+d);
    }
    void close() {
        int r=int(w.laps-first);
        if(!r) {
            for(int k:keys) check(lines[k].hits.empty(),"repeat within one lap");
            ++skipped;
        } else {
            ++measured;
            measure();
        }
        for(int c:touched) {reads[c]=0; prior[c]=-1;}
        for(int k:keys) {
            auto& l=lines[k]; l.hits.clear(); l.sites=0; l.last=l.prev=-1;
        }
        keys.clear(); touched.clear();
    }
    void measure() {
        const bool sample=w.area==64 || w.area==204 || w.area==368482 ||
            w.area==1434966 || w.area==1802580 || w.area==2538664;
        int s=0,V=0,events=0,active=0,offers=0,qsum=0,distinct=0,light=0,maxLoad=0;
        int reused=0,fixed=0,oldGap=0,newGap=0,forced=0,hot=0,match=0,allMatch=0;
        int sumFirst=0,onlyRepeat=0,stale=0,unavoidable=0,lightOffers=0,once=0;
        int depth=0;
        for(int c:touched) s+=(reads[c]>>3)<=32;
        for(int k:keys) {
            const auto& line=lines[k];
            const auto& a=line.hits;
            int d=line.sites/8;
            std::vector<Demand> any,cool;
            std::vector<int> seen,uses;
            for(size_t i=0,e;i<a.size();i=e) {
                const int lap=a[i].lap,prev=a[i].prev;
                int p=0,q=0,old=0;
                for(e=i;e<a.size() && a[e].lap==lap;++e) {
                    if(a[e].code>0) {++p; old+=a[e].opened<prev;}
                    else ++q;
                }
                if(!d && old>q) {
                    const int v=old-q;
                    int fresh=0,repeat=0,heavy=0,same=0,freshLight=0;
                    V+=v; ++events; offers+=old; qsum+=q;
                    any.push_back({v,{}}); cool.push_back({v,{}});
                    for(size_t j=i;j<e;++j) if(a[j].code>0 && a[j].opened<prev) {
                        const auto& h=a[j];
                        int c=h.code;
                        check(h.lap-h.opened>=3,"short older pair");
                        // prior is no longer needed as a lap index once the gap closes.
                        int& z=prior[c];
                        bool first=z>=0,low=(reads[c]>>3)<=32;
                        if(first) {
                            z=-1-int(seen.size());
                            seen.push_back(-1); uses.push_back(0);
                            ++fresh; light+=low; freshLight+=low;
                        }
                        int id=-1-z;
                        int added=first?-1:h.seen-seen[id];
                        if(!first) {
                            ++repeat; same+=added==0;
                            check(added>=0,"backward time");
                            oldGap+=added==0; newGap+=added>0;
                        }
                        seen[id]=h.seen;
                        maxLoad=std::max(maxLoad,++uses[id]);
                        check(2*uses[id]<=int(reads[c]>>3),"insufficient visits");
                        any.back().sites.push_back(id);
                        if(low) cool.back().sites.push_back(id); else ++heavy;
                        lightOffers+=low;
                        if(sample)
                            detail<<w.area<<','<<lap<<','<<(k<W?'x':'y')<<','<<(k%W-H)<<','
                                  <<q<<','<<v<<','<<h.opened<<','<<prev<<','<<c%W-H<<','
                                  <<c/W-H<<','<<(reads[c]>>3)<<','<<uses[id]<<','<<added<<'\n';
                    }
                    reused+=repeat; fixed+=std::max(0,repeat-q);
                    forced+=std::max(0,heavy-q);
                    hot+=heavy; onlyRepeat+=(fresh==0)*v;
                    sumFirst+=std::min(freshLight,v);
                    stale+=same; unavoidable+=std::max(0,same-q);
                    depth=std::max(depth,v);
                }
                d=std::max(0,d+q-p);
            }
            if(any.empty()) continue;
            ++active;
            distinct+=int(seen.size());
            for(int n:uses) once+=n==1;
            match+=Matching{}.solve(cool,int(seen.size()));
            allMatch+=Matching{}.solve(any,int(seen.size()));
        }
        check(offers==V+qsum && offers==distinct+reused && oldGap+newGap==reused &&
              oldGap==stale && hot+lightOffers==offers,"accounting");
        check(sumFirst<=match && match<=V-forced && match<=light && light<=s &&
              match<=allMatch && allMatch<=distinct && allMatch<=V &&
              V-allMatch<=fixed && unavoidable<=fixed,"matching");
        std::cout<<w.area<<','<<w.time<<','<<touched.size()<<','<<s<<','<<V<<','<<events
                 <<','<<active<<','<<offers<<','<<qsum<<','<<distinct<<','<<light
                 <<','<<once<<','<<maxLoad<<','<<depth<<','<<reused<<','<<fixed
                 <<','<<onlyRepeat<<','<<oldGap<<','<<newGap<<','<<unavoidable
                 <<','<<lightOffers<<','<<sumFirst<<','<<match<<','<<allMatch<<','
                 <<V-forced-match<<','<<forced<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==3,"older-openings STEPS OFFERS_CSV");
    const Clock limit=std::stoull(argv[1]);
    Run run;
    run.detail.exceptions(std::ios::failbit|std::ios::badbit);
    run.detail.open(argv[2]);
    run.detail<<"area,piece,axis,coordinate,inward,demand,opening,contact,x,y,reads,occurrence,added\n";
    std::cout<<"area,closing,sites,sites32,V,events,active,offers,inward,distinct,light,once,"
                "max_load,max_gain,reused,forced_repeat,all_repeat,no_growth,growth,forced_static,"
                "light_offers,first_light,matched_light,matched_all,repeated_light,heavy\n";
    while(run.w.time<limit) {
        if(!run.w.board[run.w.cell]) {
            if(run.start) run.close();
            run.w.step();
            run.start=run.w.time; run.first=run.w.laps;
        } else {
            check(run.w.time-run.start<1000000000,"gap too long");
            run.step();
        }
    }
    run.detail.close();
    check(bool(std::cout.flush()),"write failure");
    std::cerr<<"steps="<<run.w.time<<" area="<<run.w.area<<" no_return="<<run.skipped
             <<" measured="<<run.measured<<" unfinished="<<run.w.time-run.start<<'\n';
}
