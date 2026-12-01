#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

int main(int argc, char** argv) {
    std::uint32_t limit = 10'000'000;
    if (argc == 2) {
        const std::string_view arg{argv[1]};
        const auto result = std::from_chars(arg.data(), arg.data() + arg.size(), limit);
        if (result.ec != std::errc{} || result.ptr != arg.data() + arg.size() ||
            limit == 0 || limit > 100'000'000) {
            std::cerr << "Expected a bound between 1 and 100000000.\n";
            return 2;
        }
    } else if (argc != 1) {
        std::cerr << "Usage: check_totient_progressions [bound]\n";
        return 2;
    }

    const auto upper = limit + 24;
    std::vector<std::uint32_t> phi(upper + 1);
    for (std::uint32_t n = 1; n <= upper; ++n) {
        phi[n] = n;
    }
    for (std::uint32_t p = 2; p <= upper; ++p) {
        if (phi[p] == p) {
            for (auto n = p; n <= upper; n += p) {
                phi[n] -= phi[n] / p;
            }
        }
    }

    std::array<std::uint32_t, 6> starts{};
    std::uint32_t first = 0;
    std::uint32_t last = 0;
    std::uint32_t five_terms = 0;
    std::uint32_t missing_24 = 0;
    for (std::uint32_t x = 1; x <= limit; ++x) {
        const auto common = phi[x];
        if (phi[x + 6] != common || phi[x + 12] != common || phi[x + 18] != common) {
            continue;
        }
        ++starts[x % 6];
        if (first == 0) {
            first = x;
        }
        last = x;
        if (phi[x + 24] == common) {
            ++five_terms;
        }
        if (common % 24 != 0) {
            ++missing_24;
        }
    }
    std::cout << "Checked all starts from 1 through " << limit << '\n';
    std::cout << "Counts by residue modulo 6:";
    for (const auto count : starts) {
        std::cout << ' ' << count;
    }
    std::cout << "\nFirst and last starts: " << first << ' ' << last
              << "\nFive-term runs: " << five_terms
              << "\nCommon totients not divisible by 24: " << missing_24 << '\n';
}
