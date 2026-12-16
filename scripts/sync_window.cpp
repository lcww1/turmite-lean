// A small L/R tape for reproducing just the exceptional gap. The first
// bit tells how to turn on the first departure, low bits first.
#include "alignment_walker.hpp"
#include <fstream>
#include <iostream>

int main(int argc,char** argv) {
    check(argc==2,"sync_window FILE");
    Walker w;
    constexpr Clock a=50136320123ULL,b=50137015626ULL;
    w.runTo(a-1);
    check(w.area==3830723 && w.board[w.cell]==0,"opening discovery");
    w.step();
    std::ofstream file;
    file.exceptions(std::ios::badbit|std::ios::failbit);
    file.open(argv[1],std::ios::binary);
    std::cout<<"area,start,stop,x,y,heading,end_x,end_y,end_heading\n";
    std::cout<<w.area<<','<<a<<','<<b<<','<<w.x()<<','<<w.y()<<','<<w.heading;
    unsigned bits=0;
    while(w.time<b) {
        check(w.board[w.cell]!=0,"early discovery");
        int old=w.heading;
        w.step();
        int i=(w.time-a-1)%8;
        bits|=unsigned(w.heading==((old+1)&3))<<i;
        if(i==7 || w.time==b) {
            file.put(static_cast<char>(bits));
            bits=0;
        }
    }
    check(w.board[w.cell]==0,"closing discovery");
    file.close();
    std::cout<<','<<w.x()<<','<<w.y()<<','<<w.heading<<'\n';
    check(bool(std::cout.flush()),"header");
}
