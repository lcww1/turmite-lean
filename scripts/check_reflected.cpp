// Independent test of the odd-contact correction on every completed
// discovery gap. The pair counter uses lap parity and clocks only.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

int main(int argc,char** argv) {
    check(argc==4,"check-reflected STEPS ORIGIN_CSV EXCEPTIONS_CSV");
    const Clock limit=std::stoull(argv[1]);
    std::ifstream known(argv[2]);
    std::ofstream out(argv[3]);
    std::string row;
    check(std::getline(known,row) && out,"missing input or output");
    out<<"opening,closing,area,returns,gate_south,upper,orphans,Q,budget\n";
    Walker w;
    Clock start=0,latest[Walker::width]={};
    unsigned base=0,d=0,upper=0,lower=0,q=0,skipped=0;
    unsigned gaps=0,longGaps=0,over=0,fail=0,oddStart=0;
    while(w.time<limit) {
        if(!w.board[w.cell]) {
            if(start) {
                ++gaps;
                unsigned r=w.laps-base;
                check(w.laps%2==0 && d<=r+1 && upper==lower && upper==q+skipped,
                      "odd lap accounting");
                oddStart+=base%2;
                unsigned budget=std::min(r/2,(r+1-d)/2);
                if(upper>budget) {
                    ++over;
                    fail+=q>budget;
                    out<<start<<','<<w.time<<','<<w.area<<','<<r<<','<<d<<','<<upper<<','
                       <<skipped<<','<<q<<','<<budget<<'\n';
                }
                if(w.time-start>2*Clock(w.area)+1) {
                    ++longGaps;
                    check(bool(std::getline(known,row)),"unknown long gap");
                    std::replace(row.begin(),row.end(),',',' ');
                    std::istringstream input(row);
                    Clock a;
                    unsigned m,s,laps,south,g,pairs;
                    check(bool(input>>a>>m>>s>>laps>>south>>g>>pairs) && a==start && m==w.area
                          && laps==r && south==d && pairs==q,"wrong long gap");
                }
            }
            w.step();
            start=w.time;
            base=w.laps;
            d=upper=lower=q=skipped=0;
            continue;
        }
        const int x=w.x(),y=w.y();
        if(x && x%2==0) {
            if(!y && w.laps%2) ++upper;
            if(y==-1) {
                auto& opening=latest[Walker::half+x];
                if(w.laps%2) {
                    ++lower;
                    if(opening>=start) ++q;
                    else ++skipped;
                    opening=0;
                } else opening=w.time;
            }
        }
        w.step();
        if(!x && y==-1 && w.heading==2) ++d;
    }
    check(bool(out.flush()),"short output");
    std::cout<<"steps="<<w.time<<" area="<<w.area<<" gaps="<<gaps<<" long="<<longGaps
             <<" starts_in_odd_lap="<<oddStart<<" upper_above_budget="<<over
             <<" Q_above_budget="<<fail<<" unfinished="<<w.time-start<<'\n';
}
