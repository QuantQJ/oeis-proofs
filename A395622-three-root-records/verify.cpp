// Integer interval proof of each A395622 record through the requested cutoff.
// Generate fixed-point square roots with roots.py, one pair "index residue" per line.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using Int = std::int64_t;
constexpr Int scale = Int(1) << 60;

struct Entry {
    Int fraction;
    int index;
};

struct Best {
    Int distance = 4 * scale;
    int a = 0;
    int b = 0;

    void visit(const Entry &x, const Entry &y, Int goal) {
        Int delta = std::abs(x.fraction + y.fraction - goal);
        if (delta < distance) {
            distance = delta;
            a = std::min(x.index, y.index);
            b = std::max(x.index, y.index);
        }
    }
};

int main() {
    std::vector<Entry> sorted;
    Int previous = 4 * scale;
    int c;
    Int f;
    while (std::cin >> c >> f) {
        const int n = static_cast<int>(sorted.size());
        if (n >= 2) {
            Best best;
            best.visit(sorted[0], sorted[1], -f);
            best.visit(sorted[n-2], sorted[n-1], 3*scale-f);
            for (Int goal : {scale-f, 2*scale-f}) {
                int left = 0;
                int right = n-1;
                while (left < right) {
                    best.visit(sorted[left], sorted[right], goal);
                    if (sorted[left].fraction + sorted[right].fraction < goal) {
                        ++left;
                    } else {
                        --right;
                    }
                }
            }
            if (std::abs(best.distance - previous) <= 6) {
                std::cerr << "Increase precision for c=" << c << '\n';
                return 1;
            }
            if (best.distance < previous) {
                previous = best.distance;
                std::cout << c << ' ' << best.a << ' ' << best.b << ' ' << previous << '\n';
            }
        }
        const Entry next{f,c};
        const auto position = std::lower_bound(sorted.begin(), sorted.end(), f,
            [](const Entry &x, Int y) { return x.fraction < y; });
        sorted.insert(position, next);
    }
}
