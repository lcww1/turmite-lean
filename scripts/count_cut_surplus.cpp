// Recover signed failed-pair traffic independently from cut crossings and local tails.
// count-cut-surplus TAPE OFFSET LENGTH START_X START_Y HEADING [LINES_CSV]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Count = std::int64_t;

static void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

struct Line {
    Count positive = 0, negative = 0, tail = 0, low = 0, high = 0;
    Count signedExits() const { return positive - negative; }
};

struct LapChanges {
    Count previous = 0, rising = 0, falling = 0, rise = 0, fall = 0, low = 0, high = 0;
    void record(Count value) {
        const Count delta = value - previous;
        rising += delta > 0;
        falling += delta < 0;
        rise += std::max<Count>(0, delta);
        fall += std::max<Count>(0, -delta);
        low = std::min(low, value);
        high = std::max(high, value);
        previous = value;
    }
    void print(const char* label) const {
        std::cout << label << " rising=" << rising << " falling=" << falling
                  << " rise=" << rise << " fall=" << fall << " prefix_min=" << low
                  << " prefix_max=" << high << '\n';
    }
};

int main(int argc, char** argv) {
    require(argc == 7 || argc == 8, "expected tape, offset, length, x, y, heading, [line CSV]");
    const Count offset = std::stoll(argv[2]), length = std::stoll(argv[3]);
    const int startX = std::stoi(argv[4]), startY = std::stoi(argv[5]);
    int x = startX, y = startY, heading = std::stoi(argv[6]);
    constexpr int half = 4096, width = 2 * half;
    std::vector<std::uint8_t> slots(width * width);
    std::array<std::vector<Line>, 2> profiles{std::vector<Line>(width), std::vector<Line>(width)};
    std::ifstream tape(argv[1], std::ios::binary);
    require(offset >= 0 && length >= 0 && heading >= 0 && heading < 4, "invalid arguments");
    tape.seekg(offset);
    require(bool(tape), "cannot seek in tape");
    Count returns = 0, unmatched = 0, visited = 0;
    LapChanges rawZero, pairedZero;
    std::array<char, 65536> buffer;
    for (Count remaining = length; remaining > 0;) {
        const Count take = std::min<Count>(remaining, buffer.size());
        tape.read(buffer.data(), take);
        require(tape.gcount() == take, "short direction tape");
        for (Count j = 0; j < take; ++j) {
            const unsigned d = static_cast<unsigned char>(buffer[j]);
            require(d < 4 && d % 2 != unsigned(heading % 2), "invalid turn");
            require(x > -half+1 && x < half-2 && y > -half+1 && y < half-2, "grid guard reached");
            auto& state = slots[(half+y)*width+half+x];
            if (!(state & 16)) {
                ++visited;
                state |= 16;
            }
            const bool horizontal = d % 2, positive = d < 2;
            auto& line = profiles[horizontal ? 0 : 1][half+(horizontal ? x : y)];
            if (positive) ++line.positive; else ++line.negative;
            line.low = std::min(line.low, line.signedExits());
            line.high = std::max(line.high, line.signedExits());
            // Slots 1 and 2 open unmatched reads. Slots 3 and 4 remove the
            // signs of slots 1 and 2 respectively, regardless of the new sign.
            const unsigned slot = state & 3;
            if (slot < 2) {
                const unsigned bit = 1u << (2+slot);
                state = (state & ~bit) | (positive ? bit : 0);
                line.tail += positive ? 1 : -1;
                ++unmatched;
            } else {
                line.tail -= (state & (1u << slot)) ? 1 : -1;
                --unmatched;
            }
            state = (state & ~3u) | ((slot+1) & 3);
            x += (d == 1) - (d == 3);
            y += (d == 0) - (d == 2);
            heading = d;
            if (!x && !y && !heading) {
                ++returns;
                const auto& zero = profiles[0][half];
                rawZero.record(zero.signedExits());
                pairedZero.record((zero.signedExits() - zero.tail)/2);
            }
        }
        remaining -= take;
    }
    std::ofstream csv;
    if (argc == 8) {
        csv.open(argv[7]);
        require(bool(csv), "cannot open line CSV");
        csv << "axis,coordinate,positive_right,positive_left,endpoint,tail,signed_pairs,prefix_min,prefix_max\n";
    }
    Count gradient = 0, raw = 0, tails = 0, pairs = 0, rangeSum = 0, overlap = 0;
    for (int axis = 0; axis < 2; ++axis) {
        const auto& lines = profiles[axis];
        const int start = axis ? startY : startX, finish = axis ? y : x;
        for (int i = 1; i < width; ++i) {
            const int z = i-half;
            const auto& line = lines[i];
            const Count left = lines[i-1].positive, right = line.positive;
            const Count endpoint = (finish >= z) - (start >= z);
            const Count corrected = right - left + endpoint - line.tail;
            require(right - left + endpoint == line.signedExits(), "cut crossing mismatch");
            require(corrected % 2 == 0, "odd paired-exit count");
            gradient += std::abs(right-left);
            rangeSum += line.high - line.low;
            if ((line.signedExits() > 0) == (line.tail > 0))
                overlap += std::min(std::abs(line.signedExits()), std::abs(line.tail));
            raw += std::abs(line.signedExits());
            tails += std::abs(line.tail);
            pairs += std::abs(corrected)/2;
            if (argc == 8 && (right || left || line.negative || line.tail || endpoint || line.high != line.low))
                csv << (axis ? "row" : "column") << ',' << z << ',' << right << ',' << left
                    << ',' << endpoint << ',' << line.tail << ',' << corrected/2 << ',' << line.low << ',' << line.high << '\n';
        }
    }
    if (argc == 8) { csv.close(); require(bool(csv), "line CSV write failed"); }
    const auto& zero = profiles[0][half];
    std::cout << "returns=" << returns << " final_pose=" << x << ',' << y << ',' << heading
              << " departure_sites=" << visited << " gradient=" << gradient << " raw_variation=" << raw << " unmatched=" << unmatched
              << " tail_variation=" << tails << " overlap=" << overlap << " prefix_ranges=" << rangeSum << " P=" << pairs << '\n'
              << "column_zero right=" << zero.positive << " left=" << profiles[0][half-1].positive
              << " raw=" << zero.signedExits() << " tail=" << zero.tail
              << " signed_pairs=" << (zero.signedExits()-zero.tail)/2 << '\n';
    rawZero.print("column_zero_raw_at_returns");
    pairedZero.print("column_zero_pairs_at_returns");
}
