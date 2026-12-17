// Generate independent split points from blank, each at a discovery.
// No gap is split. The last field can be compared with the joint audit.
#include "alignment_walker.hpp"
#include <fstream>
#include <iostream>
#include <string>

int main() {
    Walker w;
    for (unsigned k : {3000000u,4254538u,5400000u,6376629u,6679851u}) {
        while (w.area<k || w.board[w.cell]) w.step();
        check(w.area==k,"split");
        std::ofstream out(std::to_string(k)+".bin",std::ios::binary);
        out.exceptions(std::ios::badbit|std::ios::failbit);
        out<<"LLRR "<<w.time<<' '<<w.area<<' '<<w.x()<<' '<<w.y()<<' '<<w.heading
           <<' '<<w.laps<<' '<<w.width<<'\n';
        out.write(reinterpret_cast<char*>(w.board.data()),w.board.size());
        out.close();
        std::cout<<k<<' '<<w.time<<std::endl;
    }
}
