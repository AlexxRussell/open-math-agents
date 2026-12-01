#include <array>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>

using Polynomial = std::array<int, 17>;

int symmetry_count(const Polynomial& f) {
    bool negation = true, reciprocation = true, both = true;
    for (int i = 0; i <= 16; ++i) {
        const int sign = i % 2 ? -1 : 1;
        const int reversed = f[16] * f[16 - i];
        negation = negation && f[i] == sign * f[i];
        reciprocation = reciprocation && f[i] == reversed;
        both = both && f[i] == sign * reversed;
    }
    return 1 + negation + reciprocation + both;
}

int simple_root_count(const Polynomial& f, int p) {
    int roots = 0;
    // Zero cannot be a root because the constant coefficient is ±1.
    for (int a = 1; a < p; ++a) {
        int value = 1, derivative = 0;
        for (int i = 1; i <= 16; ++i) {
            derivative = (derivative * a + value) % p;
            value = (value * a + f[i] + p) % p;
        }
        if (value == 0) {
            if (derivative == 0)
                return -1;
            ++roots;
        }
    }
    return roots;
}

int main() {
    constexpr std::array primes{
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137
    };
    std::ios::sync_with_stdio(false);
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream row(line);
        Polynomial f{};
        char separator;
        for (int& coefficient : f)
            if (!(row >> separator >> coefficient) || coefficient < -1 || coefficient > 1)
                return 1;
        if (f[0] != 1 || f[16] == 0 || !(row >> separator) || separator != ']')
            return 1;

        const int stabilizer = symmetry_count(f);
        int bound = 16;
        for (int p : primes) {
            const int roots = simple_root_count(f, p);
            if (roots >= 0)
                bound = std::gcd(bound, roots);
            if (bound == stabilizer)
                break;
        }
        if (bound > stabilizer) {
            std::cout << bound << ' ' << stabilizer;
            for (int coefficient : f)
                std::cout << ' ' << coefficient;
            std::cout << '\n';
        }
    }
}
