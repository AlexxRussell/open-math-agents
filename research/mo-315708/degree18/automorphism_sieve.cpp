#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using Polynomial = std::vector<int>;

int symmetry_count(const Polynomial& f) {
    bool negation = true, reciprocation = true, both = true;
    const int degree = f.size() - 1;
    for (int i = 0; i <= degree; ++i) {
        const int sign = i % 2 ? -1 : 1;
        const int reversed = f[degree] * f[degree - i];
        negation = negation && f[i] == sign * f[i];
        reciprocation = reciprocation && f[i] == reversed;
        both = both && f[i] == sign * reversed;
    }
    return 1 + negation + reciprocation + both;
}

int simple_root_count(const Polynomial& f, int p) {
    Polynomial residues;
    residues.reserve(f.size());
    for (int coefficient : f)
        residues.push_back((coefficient % p + p) % p);
    int roots = 0;
    for (int a = 1; a < p; ++a) {
        int value = 1, derivative = 0;
        for (size_t i = 1; i < residues.size(); ++i) {
            derivative = (derivative * a + value) % p;
            value = (value * a + residues[i]) % p;
        }
        if (value == 0) {
            if (derivative == 0)
                return -1;
            ++roots;
        }
    }
    return roots;
}

int main(int argc, char** argv) {
    if (argc != 2)
        return 1;
    const int degree = std::atoi(argv[1]);
    if (degree < 13 || degree > 18)
        return 1;
    constexpr std::array primes{
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
        127, 131, 137, 139, 149, 151, 157, 163, 167
    };
    std::ios::sync_with_stdio(false);
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream row(line);
        Polynomial f(degree + 1);
        char separator;
        for (int i = 0; i <= degree; ++i)
            if (!(row >> separator >> f[i]) || separator != (i ? ',' : '['))
                return 1;
        if (f[0] != 1 || std::abs(f[degree]) != 1 || !(row >> separator) || separator != ']')
            return 1;

        const int stabilizer = symmetry_count(f);
        int bound = degree;
        for (int p : primes) {
            const int roots = simple_root_count(f, p);
            if (roots >= 0)
                bound = std::gcd(bound, roots);
            if (bound == stabilizer)
                break;
        }
        if (bound > stabilizer)
            std::cout << bound << ' ' << stabilizer << ' ' << line << '\n';
    }
}
