// Count unordered factorizations by introducing allowable factors in order.
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

bool skips_prime(unsigned n) {
    bool missing = false;
    for (unsigned p = 2; n > 1; ++p) {
        bool prime = true;
        for (unsigned d = 2; d <= p/d; ++d)
            if (p % d == 0) { prime = false; break; }
        if (!prime) continue;
        if (n % p != 0) { missing = true; continue; }
        if (missing) return true;
        do { n /= p; } while (n % p == 0);
    }
    return false;
}

int main() {
    constexpr unsigned limit = 70761600;
    std::vector<std::uint32_t> ways(limit + 1, 0);
    ways[1] = 1;
    for (unsigned factor = 2; factor <= limit; ++factor) {
        unsigned end = limit / factor;
        for (unsigned k = 1; k <= end; ++k) {
            auto &target = ways[k * factor];
            if (ways[k] > std::numeric_limits<std::uint32_t>::max() - target) return 2;
            target += ways[k];
        }
    }
    unsigned record = 0;
    for (unsigned n = 2; n <= limit; ++n) {
        unsigned proper = ways[n] - 1;
        if (proper < record) continue;
        record = proper;
        if (skips_prime(n)) std::cout << n << " " << proper << "\n";
    }
}
