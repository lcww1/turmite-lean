// Inspect the actual pending inventory in the 643 delayed records.
// The opening phase of a once-visited site cannot be inferred from a
// direction tape. Read it from the blank walk, including these sites.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>

namespace {
constexpr int W=Walker::width,H=W/2;
struct Target { int piece,last,p,q,carry; };
struct Read { int piece; short slot; bool outward,even; };
struct Line { std::vector<Read> reads; std::vector<Target> targets; };
struct Extent { int x0=0,x1=0,y0=0,y1=0; };
void report(int k,const Line& line,const std::vector<Extent>& span) {
    const auto& a=line.reads;
    // Positive timestamps are pending outward, negative inward.
    // Add one so a pair opened on piece zero is representable.
    std::vector<int> pending(W),seen(W,-1);
    size_t i=0;
    int contact=-1,reach=-1;
    auto advance=[&](int stop) {
        while(i<a.size() && a[i].piece<stop) {
            auto u=a[i++];
            contact=u.piece;
            if(u.outward) reach=contact;
            seen[u.slot]=contact;
            pending[u.slot]=u.even ? (contact+1)*(u.outward?1:-1) : 0;
        }
    };
    for(auto [j,b,p,q,carry]:line.targets) {
        advance(b+1);
        auto cut=pending;
        advance(j);
        check(contact>=reach && reach>=b,"missed previous record");
        std::vector<int> first(W);
        int out=0,in=0;
        for(size_t z=i;z<a.size() && a[z].piece==j;++z) {
            auto u=a[z];
            if(first[u.slot]) {
                check(!pending[u.slot] && u.outward!=(first[u.slot]>0),"double pass");
                continue;
            }
            first[u.slot]=u.outward?1:-1;
            int t=pending[u.slot];
            if(t) {
                check(!u.even,"lost pairing phase");
                bool same=(t>0)==u.outward;
                check(same==((j+1-std::abs(t))%2==1),"incorrect release");
                if(same) {out+=u.outward; in+=!u.outward;}
            }
        }
        check(p==out && q==in,"count mismatch");
        int wait=0,lost=0,wrong=0,unused=0,paid=0,cancel=0,atLast=0,remote=0;
        for(int s=0;s<W;++s) if(cut[s]>0) {
            ++wait;
            if(seen[s]>b) {++lost; continue;}
            check(pending[s]==cut[s],"changed survivor");
            int u=cut[s]-1;
            if((j-u)%2==0) {
                ++wrong;
                if(first[s]) { ++cancel; check(first[s]<0,"wrong sign"); }
            } else if(!first[s]) ++unused;
            else {
                ++paid; atLast+=u==b; remote+=u<b;
                check(first[s]>0,"wrong direction");
            }
        }
        check(wait==lost+wrong+unused+paid && paid==carry,"inventory mismatch");
        // Largest signed coordinate reached in the complete intervening laps.
        int z=k%W-H,depth=0;
        for(int t=b+1;t<j;++t) {
            const auto& e=span[t];
            depth=std::max(depth,k<W ? (z>0 ? e.x1 : -e.x0) : (z>=0 ? e.y1 : -e.y0));
        }
        check((depth>std::abs(z))==(reach>b),"cut test");
        if(depth<std::abs(z)) check(contact==b,"interior contact");
        std::cout<<j<<','<<(k<W?'x':'y')<<','<<z<<','<<b<<','<<contact<<','<<reach<<','
                 <<depth<<','<<p<<','<<q<<','<<wait<<','<<lost<<','<<wrong<<','<<cancel
                 <<','<<unused<<','<<paid<<','<<atLast<<','<<remote<<'\n';
    }
}
}
int main(int argc,char** argv) {
    check(argc==2,"inventory ZERO_EVENTS_CSV");
    std::vector<Line> lines(2*W);
    std::ifstream input(argv[1]);
    std::string row;
    std::getline(input,row);
    int count=0;
    while(std::getline(input,row)) {
        std::replace(row.begin(),row.end(),',',' ');
        std::istringstream r(row);
        int j,z,entry,p,q,b,prev,balanced,begin,old,c;
        char axis;
        check(bool(r>>j>>axis>>z>>entry>>p>>q>>b>>prev>>balanced>>begin>>old>>c),"bad row");
        if(b<0 || b!=prev || j==b+1) continue;
        lines.at((axis=='x'?0:W)+H+z).targets.push_back({j,b,p,q,c});
        ++count;
    }
    check(input.eof() && count==643,"missing records");
    Walker w;
    w.runTo(24802372946ULL);
    check(w.area==2538664,"incorrect opening");
    unsigned start=w.laps;
    std::vector<Extent> span(1);
    while(w.board[w.cell]) {
        int z=w.x(),y=w.y(),lap=int(w.laps-start);
        if(lap==int(span.size())) span.emplace_back();
        auto& r=span[lap];
        r.x0=std::min(r.x0,z); r.x1=std::max(r.x1,z);
        r.y0=std::min(r.y0,y); r.y1=std::max(r.y1,y);
        bool even=(w.board[w.cell]&1)==0;
        w.step();
        bool col=w.heading%2;
        int k=col?H+z:W+H+y;
        if(lines[k].targets.empty()) continue;
        bool out=(w.heading<2)==(col?z>0:y>=0);
        lines[k].reads.push_back({lap,short(H+(col?y:z)),out,even});
    }
    check(w.time==24857712405ULL && w.laps-start==194006,"incorrect closing");
    std::cout<<"piece,axis,coordinate,record,contact,reach,depth,outward,inward,waiting,lost,"
                "wrong_parity,cancelled,unreached,carried,on_record,older\n";
    for(int k=0;k<2*W;++k) if(!lines[k].targets.empty()) report(k,lines[k],span);
    check(bool(std::cout.flush()),"write error");
}
