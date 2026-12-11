// Replay blank LLRR and export one direction byte per old-cell departure.
// c++ -O3 -std=c++17 replay_alignment_windows.cpp -o replay-windows
// replay-windows OUTPUT_DIRECTORY [NUMBER_OF_WINDOWS]
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Clock = std::uint64_t;
struct Window {
    Clock previousDiscovery, plateauStart, plateauEnd, nextDiscovery;
    unsigned area, firstLap, endLap;
};

// The 64-cell control, then the first archived plateaus longer than
// 14m, 16m and 18m, in that order. Selection uses only clocks and area.
constexpr Window windows[] = {
    {311, 332, 1072, 1111, 64, 25, 88},
    {912666709, 912684372, 918383096, 918397337, 368482, 5000173, 5029502},
    {13812217135, 13812255476, 13843997920, 13844055361, 1802580, 49071421, 49185902},
    {24802372945, 24802392524, 24857629432, 24857712405, 2538664, 80486371, 80680376}
};

static void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

struct Walker {
    static constexpr int width = 8192, half = width / 2, origin = half * width + half;
    const std::array<int, 4> delta{width, 1, -width, -1};
    std::vector<std::uint8_t> board = std::vector<std::uint8_t>(width * width);
    Clock time = 0;
    int cell = origin, heading = 0;
    unsigned area = 0, laps = 0;

    Walker() {
        for (int i = 0; i < width; ++i) {
            board[i] = board[(width - 1) * width + i] = 128;
            board[i * width] = board[i * width + width - 1] = 128;
        }
    }

    bool home() const { return cell == origin && heading == 0; }
    int x() const { return cell % width - half; }
    int y() const { return cell / width - half; }
    bool corner() const {
        return (board[cell-1] == 0 || board[cell+1] == 0)
            && (board[cell-width] == 0 || board[cell+width] == 0);
    }
    void step() {
        const unsigned s = board[cell];
        check(s != 128, "walk reached the finite guard border");
        area += (s == 0);
        heading = (heading + ((s & 2) ? 1 : 3)) & 3;
        board[cell] = 4 | ((s + 1) & 3);
        cell += delta[heading];
        laps += home();
        ++time;
    }
    void runTo(Clock stop) { while (time < stop) step(); }
};

int main(int argc, char** argv) {
    check(argc == 2 || argc == 3, "expected output directory and optional window count");
    const int count = argc == 3 ? std::stoi(argv[2]) : 4;
    check(count >= 1 && count <= 4, "window count must lie between 1 and 4");
    const std::filesystem::path output(argv[1]);
    std::filesystem::create_directories(output);
    Walker w;
    for (int i = 0; i < count; ++i) {
        const auto& p = windows[i];
        w.runTo(p.previousDiscovery);
        check(w.area + 1 == p.area && w.board[w.cell] == 0, "opening discovery mismatch");
        w.step();
        const int x = w.x(), y = w.y(), h = w.heading;
        const auto stem = std::to_string(p.plateauStart);
        check(!std::filesystem::exists(output / (stem + ".bin")), "output file already exists");
        std::ofstream tape(output / (stem + ".bin"), std::ios::binary);
        check(bool(tape), "cannot create direction file");
        std::vector<char> bytes;
        bytes.reserve(p.nextDiscovery - w.time);
        std::ofstream corners(output / (stem + ".corner-laps.csv"));
        corners << "lap_start,lap_end,corner_departures\n";
        Clock lapStart = p.plateauStart;
        unsigned contacts = 0;
        while (w.time < p.nextDiscovery) {
            if (w.time == p.plateauStart) check(w.home() && w.laps == p.firstLap, "opening lap mismatch");
            if (w.time == p.plateauEnd) check(w.home() && w.laps == p.endLap, "closing lap mismatch");
            bool inPlateau = p.plateauStart <= w.time && w.time < p.plateauEnd;
            if (inPlateau) contacts += w.corner();
            w.step();
            if (inPlateau && w.home()) {
                if (contacts) corners << lapStart << ',' << w.time << ',' << contacts << '\n';
                lapStart = w.time;
                contacts = 0;
            }
            bytes.push_back(static_cast<char>(w.heading));
        }
        check(w.area == p.area && w.board[w.cell] == 0, "gap contains a discovery or has the wrong end");
        tape.write(bytes.data(), bytes.size());
        tape.close();
        corners.close();
        check(bool(tape) && bool(corners), "direction or corner-lap file write failed");
        std::cout << p.plateauStart << ' ' << p.previousDiscovery+1 << ' ' << p.nextDiscovery
                  << ' ' << p.area << ' ' << x << ' ' << y << ' ' << h << std::endl;
    }
}
