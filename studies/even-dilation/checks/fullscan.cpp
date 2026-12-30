// Mixed literal words of length 2 through 8. Neither walk stops at the old grid edge.
// We report the first step where the old 3000 by 3000 grid test would have stopped.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

struct Trace {
    std::vector<int> home;
    int edge = 0;
};

Trace run(const std::string& word, int steps) {
    Trace out;
    std::unordered_map<std::uint64_t, unsigned char> board;
    int x = 0, y = 0, dx = 0, dy = 1;
    for (int t = 1; t <= steps; ++t) {
        auto key = (std::uint64_t(std::uint32_t(x)) << 32) | std::uint32_t(y);
        auto& c = board[key];
        const int sign = word[c] == 'R' ? 1 : -1;
        const int old_dx = dx;
        dx = sign * dy;
        dy = -sign * old_dx;
        if (++c == word.size()) c = 0;
        x += dx;
        y += dy;
        if (!out.edge && (x >= 1499 || y >= 1499 || x <= -1500 || y <= -1500)) out.edge = t;
        if (x == 0 && y == 0 && dy == 1) out.home.push_back(t);
    }
    return out;
}

// For a mixed word, all cyclic runs are even exactly when one pairing phase works.
bool is_even(const std::string& word) {
    const int n = static_cast<int>(word.size());
    if (n % 2) return false;
    for (int offset : {0, 1}) {
        bool paired = true;
        for (int j = offset; j < n; j += 2) paired &= word[j] == word[(j+1)%n];
        if (paired) return true;
    }
    return false;
}

int main() {
    int evenCount=0, oddCount=0, weakCount=0, lastMismatch=0;
    std::cout << "u,even,base_edge,double_edge,n1,n2,weak,first_bad_i,base_t,double_t,first_missed_time\n";
    for (int n = 2; n <= 8; ++n) {
        for (int a = 1; a < (1<<n)-1; ++a) {
            std::string word, doubled;
            for (int j = 0; j < n; ++j) {
                const char c = ((a>>j)&1) ? 'R' : 'L';
                word += c;
                doubled += std::string(2,c);
            }
            const Trace b = run(word, 400000), d = run(doubled, 800000);
            int miss = 0, first = 0, tb = 0, td = 0;
            for (std::size_t i = 0; i < b.home.size(); ++i) {
                // Arrays start at zero. Return i+1 pairs with return 2(i+1).
                const int x = 2*i+1 < d.home.size() ? d.home[2*i+1] : -1;
                if (!first && x != 2*b.home[i]) {
                    first = static_cast<int>(i+1);
                    tb = b.home[i];
                    td = x;
                }
                if (!miss && !std::binary_search(d.home.begin(),d.home.end(),2*b.home[i])) miss = b.home[i];
            }
            if (is_even(word)) {
                if (first || miss || b.home.empty()) return 1;
                ++evenCount;
            } else {
                if (!first || td<=0) return 1;
                ++oddCount;
                weakCount+=!miss;
                lastMismatch=std::max(lastMismatch,tb);
            }
            std::cout << word << ',' << is_even(word) << ',' << b.edge << ',' << d.edge << ','
                      << b.home.size() << ',' << d.home.size() << ',' << !miss << ',' << first << ','
                      << tb << ',' << td << ',' << miss << '\n';
        }
    }
    if (evenCount!=44 || oddCount!=450 || weakCount!=12 || lastMismatch!=3496) {
        std::cerr << "Unexpected return survey totals\n";
        return 1;
    }
}
