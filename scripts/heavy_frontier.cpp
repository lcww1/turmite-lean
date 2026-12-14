// Independent of the phase and matching counters. Flood only the heavy
// component of the origin, counting each distinct light neighbour once.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

int main(int argc,char** argv) {
    check(argc==2,"heavy_frontier OLDER_CSV");
    Walker w;
    std::vector<int> counts(Walker::width*Walker::width);
    std::vector<int> touched,queue;
    std::ifstream input(argv[1]);
    std::string row;
    check(bool(std::getline(input,row)) && row=="area,closing,sites32,V,matched_all,matched_light,repeated_light,heavy","header");
    std::cout<<"area,closing,sites32,H,origin,component,frontier,medium,outer\n";
    int total=0;
    while(std::getline(input,row)) {
        std::replace(row.begin(),row.end(),',',' ');
        std::istringstream in(row);
        unsigned area;
        Clock end;
        int light,v,m,b,r,h;
        check(bool(in>>area>>end>>light>>v>>m>>b>>r>>h),"malformed row");
        if(!h) continue;
        check(w.area<area && w.time<end,"order");
        while(w.area<area) w.step();
        check(w.time<end && end-w.time<1000000000,"gap guard");
        while(w.time<end) {
            check(w.board[w.cell]!=0,"early discovery");
            if(!counts[w.cell]++) touched.push_back(w.cell);
            w.step();
        }
        check(!w.board[w.cell],"wrong end");
        int home=counts[w.origin],boundary=0,medium=0,outer=0;
        if(home>32) {
            queue.push_back(w.origin);
            counts[w.origin]=-home;
        }
        for(size_t i=0;i<queue.size();++i) {
            int c=queue[i];
            for(int d:w.delta) {
                auto& f=counts[c+d];
                if(f<=0) continue;
                if(f>32) queue.push_back(c+d);
                else {++boundary; medium+=f>=7;}
                f=-f;
            }
        }
        // A second ring, restricted to light sites. The first ring
        // is exactly the sites with negative counts of magnitude <=32.
        int seen=0;
        for(int c:touched) {
            if(std::abs(counts[c])>32) continue;
            ++seen;
            if(counts[c]<0) continue;
            for(int d:w.delta) if(-32<=counts[c+d] && counts[c+d]<0) {++outer; break;}
        }
        check(seen==light,"light count");
        std::cout<<area<<','<<end<<','<<light<<','<<h<<','<<home<<','<<queue.size()<<','
                 <<boundary<<','<<medium<<','<<outer<<'\n';
        for(int c:touched) counts[c]=0;
        queue.clear(); touched.clear(); ++total;
    }
    check(input.eof() && bool(std::cout.flush()),"I/O");
    std::cerr<<"positive="<<total<<" last_step="<<w.time<<'\n';
}
