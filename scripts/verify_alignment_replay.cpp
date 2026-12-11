// Independent blank replay for the late window. Alternate a horizontal and
// a vertical move, with only the signed incoming coordinate direction as state.
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Clock = std::uint64_t;
constexpr Clock first = 24802372946, opening = 24802392524, suffix = 24802581512;
constexpr Clock closing = 24857629432, last = 24857712405;
constexpr int width = 8192, half = width/2;

static void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

static void snapshot(const std::filesystem::path& output, const std::vector<std::uint8_t>& board,
                     Clock t, int x, int y, int sign) {
    const auto path = output/(std::to_string(t)+".json");
    check(!std::filesystem::exists(path), "snapshot already exists");
    std::ofstream f(path);
    f << "{\"format\":\"turmite-golly-state-v1\",\"rule\":\"LLRR\",\"step\":" << t
      << ",\"head\":[" << x << ',' << y << ',' << (sign > 0 ? 0 : 2) << ",1],\"cells\":[";
    bool comma = false;
    for (int yy=-32; yy<=32; ++yy) {
        for (int xx=-32; xx<=32; ++xx) {
            const unsigned colour = board[(yy+half)*width+xx+half] % 4;
            if (colour) {
                if (comma) f << ',';
                f << '[' << xx << ',' << yy << ',' << colour << ']';
                comma = true;
            }
        }
    }
    f << "]}\n";
    f.close();
    check(bool(f), "snapshot write failed");
}

int main(int argc, char** argv) {
    check(argc == 3, "verify-alignment-replay GAP_TAPE FRESH_SNAPSHOT_DIRECTORY");
    std::ifstream tape(argv[1], std::ios::binary);
    std::vector<unsigned char> expected(last-first);
    tape.read(reinterpret_cast<char*>(expected.data()),expected.size());
    check(static_cast<size_t>(tape.gcount()) == expected.size() && tape.peek() == EOF, "wrong tape size");
    const std::filesystem::path output(argv[2]);
    std::filesystem::create_directories(output);
    std::vector<std::uint8_t> board(width*width);
    std::vector<std::uint8_t> seen(width*width);
    unsigned earlyCorners = 0, laterCorners = 0;
    int x=0, y=0, vertical=1;
    auto turnRight = [&](Clock t) {
        check(x>1-half && x<half-1 && y>1-half && y<half-1, "walk reached guard border");
        const int pos = (y+half)*width+x+half;
        if (opening <= t && t < closing) {
            check(seen[pos], "fresh cell inside plateau");
            const bool corner = (!seen[pos-1] || !seen[pos+1]) && (!seen[pos-width] || !seen[pos+width]);
            if (t < suffix) earlyCorners += corner; else laterCorners += corner;
        }
        seen[pos] = 1;
        // Byte rollover preserves the low two bits of a site's visit count.
        return (board[pos]++ & 2) != 0;
    };
    auto verify = [&](Clock t, int direction) {
        if (t >= first) check(expected[t-first] == direction, "recorded exit disagrees with replay");
    };
    for (Clock t=0; t<last; t+=2) {
        if (t == opening || t == opening+2 || t == opening+8 || t == opening+32) {
            if (t == opening) check(x == 0 && y == 0 && vertical == 1, "unexpected opening pose");
            snapshot(output,board,t,x,y,vertical);
        }
        if (t == suffix || t == closing) check(x == 0 && y == 0 && vertical == 1, "unexpected return pose");
        const int horizontal = turnRight(t) ? vertical : -vertical;
        x += horizontal;
        verify(t,horizontal > 0 ? 1 : 3);
        if (t+1 == last) break;
        vertical = turnRight(t+1) ? -horizontal : horizontal;
        y += vertical;
        verify(t+1,vertical > 0 ? 0 : 2);
    }
    check(earlyCorners == 6 && laterCorners == 0, "corner counts disagree");
    std::cout << "Matched all " << expected.size() << " physical directions.\n";
}
