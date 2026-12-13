// Blank LLRR. Net the aligned completions on each line in each
// physical lap piece, then match positive drift to older negative drift.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,H=Walker::half;
struct Line {
    int sites=0,last=-1;
    std::vector<int> drift;
    void put(int lap,int sign) {
        if(lap!=last) { drift.push_back(0); last=lap; }
        drift.back()+=sign;
    }
};
struct Profile {
    int score=0,peak=0,drop=0,before=0,low=0,after=0;
    void step(int d) {
        score+=d;
        if(score>peak) {
            before=drop;
            low=peak=score;
            after=0;
        }
        drop=std::max(drop,peak-score);
        low=std::min(low,score);
        after=std::max(after,score-low);
    }
};
struct Bank {
    int kept=0,unmatched=0;
    void step(int d,int cap) {
        unmatched+=std::max(0,d-kept);
        kept=std::clamp(kept-d,0,cap);
    }
};
struct Run {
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
        if((phase&1) && (v&7u)==4+d && k!=W+H-1) {
            bool pos=d%2 ? c%W>H : c/W>=H;
            lines[k].put(lap,(d<2)==pos ? 1 : -1);
        }
        v=(v&~7u)+8+((phase&1)?1:4+d);
    }
    void close() {
        int r=int(w.laps-first);
        if(!r) {
            for(int k:keys) check(lines[k].drift.empty(),"repeat within one lap");
            ++skipped;
        } else {
            ++measured;
            measure(r);
        }
        for(int c:touched) reads[c]=0;
        for(int k:keys) {
            auto& l=lines[k]; l.drift.clear(); l.sites=0; l.last=-1;
        }
        keys.clear(); touched.clear();
    }
    void measure(int r) {
        int light=0;
        for(int c:touched) light+=(reads[c]>>3)<=32;
        int gains=0,losses=0,records=0,bands=0,active=0,fee=0;
        int all=0,exc=0,pre=0,post=0,hard=0,hardActive=0,price=0;
        int above=0,zero=0,zeroExtra=0,zeroNeed=0,peakNeed=0,peakLine=0;
        std::array<int,7> out{};
        for(int k:keys) {
            const auto& l=lines[k];
            if(l.drift.empty()) continue;
            int s=l.sites,b=s/8;
            std::array<int,7> cap{0,b,2*b,4*b,s,2*s,4*s};
            std::array<Bank,7> ledger{};
            Profile p;
            for(int d:l.drift) {
                if(!d) continue;
                p.step(d);
                gains+=std::max(0,d); losses+=std::max(0,-d);
                for(size_t j=0;j<cap.size();++j) ledger[j].step(d,cap[j]);
            }
            int need=std::max(p.before,p.after);
            int cost=std::max(0,p.peak-b);
            records+=p.peak; bands+=std::min(b,p.peak);
            fee+=cost;
            active+=cost>0;
            all+=need; pre+=p.before; post+=p.after;
            exc+=need>0;
            hard+=need>s; hardActive+=need>s && cost>0;
            price+=std::max(0,need-s);
            above+=need>4*b;
            if(need>peakNeed) {peakNeed=need; peakLine=k;}
            int last=gains;
            for(size_t j=0;j<cap.size();++j) {
                int n=ledger[j].unmatched;
                check(n<=last && n>=p.peak && (n==p.peak)==(cap[j]>=need),"reserve threshold");
                last=n;
                out[j]+=std::max(0,n-b);
            }
            if(k==H) {
                zero=cost; zeroExtra=std::max(0,ledger[3].unmatched-b)-cost; zeroNeed=need;
            }
        }
        check(records==bands+fee,"band total");
        std::cout<<start<<','<<w.time<<','<<w.area<<','<<touched.size()<<','<<r<<','<<light
                 <<','<<gains<<','<<losses<<','<<records<<','<<bands<<','<<fee<<','<<active;
        for(int n:out) std::cout<<','<<n;
        std::cout<<','<<all<<','<<pre<<','<<post<<','<<exc<<','<<above<<','<<hard
                 <<','<<hardActive<<','<<price<<','<<zero<<','<<zeroExtra<<','<<zeroNeed
                 <<','<<peakNeed<<','<<(peakNeed?(peakLine<W?"x":"y"):"none")
                 <<','<<(peakNeed?peakLine%W-H:0)<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==2,"return-bias STEPS");
    const Clock limit=std::stoull(argv[1]);
    Run run;
    std::cout<<"opening,closing,area,sites,returns,sites32,gains,losses,records,absorbed,L,active,"
                "c0,c1,c2,c4,cs,c2s,c4s,need,before,after,nonzero,over4,overS,active_overS,"
                "excess_need,column0,extra4_zero,need_zero,max_need,axis,line\n";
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
    check(bool(std::cout.flush()),"write failure");
    std::cerr<<"steps="<<run.w.time<<" area="<<run.w.area<<" no_return="<<run.skipped
             <<" measured="<<run.measured<<" unfinished="<<run.w.time-run.start<<'\n';
}
