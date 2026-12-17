#include "alignment_walker.hpp"
#include <fstream>
#include <iostream>
#include <string>

static void save(const Walker& w,const std::string& name) {
    std::ofstream out(name,std::ios::binary);
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<"LLRR "<<w.time<<' '<<w.area<<' '<<w.x()<<' '<<w.y()<<' '<<w.heading
       <<' '<<w.laps<<' '<<w.width<<'\n';
    out.write(reinterpret_cast<const char*>(w.board.data()),w.board.size());
    out.close();
    std::cout<<w.area<<' '<<w.time<<std::endl;
}
int main(int argc,char** argv) {
    check(argc==2,"need anchor");
    Walker w;
    int x,y,width;
    std::string word;
    std::ifstream in(argv[1],std::ios::binary);
    check(bool(in>>word>>w.time>>w.area>>x>>y>>w.heading>>w.laps>>width),"anchor");
    check(width==w.width && word=="LLRR" && in.get()=='\n',"header");
    w.cell=w.origin+x+y*w.width;
    in.read(reinterpret_cast<char*>(w.board.data()),w.board.size());
    check(in.gcount()==w.width*w.width && in.get()==-1 && !w.board[w.cell],"board");
    for(unsigned k:{8600000u,9200000u}) {
        while(w.area<k || w.board[w.cell]) w.step();
        check(w.area==k,"split");
        save(w,std::to_string(k)+".bin");
    }
    w.runTo(250000000000ULL);
    save(w,"final.bin");
}
