// Split the extension at discovery boundaries. Rewind to the published
// predecessor of the unfinished gap by replaying the earlier anchor.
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
    std::cout<<name<<' '<<w.area<<' '<<w.time<<std::endl;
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
    check(w.area==10346308 && w.time==275000822767ULL,"midpoint");
    while(w.area<10877627 || w.board[w.cell]) w.step();
    check(w.area==10877627 && w.time<300000000000ULL,"censored gap");
    save(w,"open.bin");
    w.runTo(300000000000ULL);
    save(w,"join.bin");
    w.runTo(325000000000ULL);
    while(w.board[w.cell]) w.step();
    check(w.time<350000000000ULL,"late split");
    save(w,"mid.bin");
    w.runTo(350000000000ULL);
    save(w,"end.bin");
}
