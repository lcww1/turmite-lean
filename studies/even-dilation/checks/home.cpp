// Direct count at the four home poses, before each move. North is positive y.
// The separate return statistic uses just (0,0,North).
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>

int main() {
    constexpr int S = 2048;
    const int dx[] = {0,1,0,-1}, dy[] = {1,0,-1,0};
    const int hx[] = {0,1,1,0}, hy[] = {0,0,-1,-1};
    std::cout << "rule,steps,home_steps,latest_return_at_or_before,home_steps_at_return,x,y,heading,home_colourings\n";
    for (std::string word : {"RRRRLL", "RRRRRRRRLLLL"}) {
        const int n = static_cast<int>(word.size());
        std::vector<std::uint8_t> paint(S*S, 0);
        auto at = [&](int x, int y) -> std::uint8_t& {
            if (std::abs(x) >= S/2 || std::abs(y) >= S/2) {
                std::cerr << "Grid too small, incomplete run\n";
                std::exit(1);
            }
            return paint[(x+S/2) + S*(y+S/2)];
        };
        int x = 0, y = 0, heading = 0, home = 0, last = 0, at_return = 0;
        std::set<int> seen;
        for (int t=0; t<=100000000; ++t) {
            if (x==0 && y==0 && heading==0) { last=t; at_return=home; }
            if (t==49999992 || t==50000000 || t==99999984 || t==100000000) {
                std::cout << word << ',' << t << ',' << home << ',' << last << ',' << at_return
                          << ',' << x << ',' << y << ',' << "NESW"[heading] << ',' << seen.size() << '\n';
            }
            if (t==100000000) break;
            if (x==hx[heading] && y==hy[heading]) {
                ++home;
                int key=heading;
                for (int i=0; i<4; ++i) key=key*n+at(hx[i],hy[i]);
                seen.insert(key);
            }
            auto& c = at(x,y);
            heading=(heading+(word[c]=='L'?3:1))%4;
            c=(c+1)%n;
            x+=dx[heading];
            y+=dy[heading];
        }
    }
}
