#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

template<int N>
using Poly = std::array<int, N + 1>;

template<int N>
Poly<N> canonical(const Poly<N>& poly) {
    Poly<N> negative{}, reciprocal{}, negative_reciprocal{};
    for (int i = 0; i <= N; ++i) {
        const int sign = i % 2 ? -1 : 1;
        negative[i] = sign * poly[i];
        reciprocal[i] = poly[N] * poly[N - i];
        negative_reciprocal[i] = sign * reciprocal[i];
    }
    return std::min({poly, negative, reciprocal, negative_reciprocal});
}

template<int N>
bool has_linear_factor(const Poly<N>& poly) {
    int at_one = 0, at_minus_one = 0;
    for (int c : poly) {
        at_one += c;
        at_minus_one = c - at_minus_one;
    }
    return at_one == 0 || at_minus_one == 0;
}

template<int N, typename Consumer>
void signed_canonical(Consumer consume) {
    Poly<N> poly{};
    poly[0] = 1;
    std::fill(poly.begin() + 1, poly.end(), -1);
    while (true) {
        for (int constant : {-1, 1}) {
            poly[N] = constant;
            if (canonical<N>(poly) == poly)
                consume(poly);
        }
        int i = N - 1;
        while (i > 0 && poly[i] == 1) {
            poly[i] = -1;
            --i;
        }
        if (i == 0)
            break;
        ++poly[i];
    }
}

template<int N>
void print(const Poly<N>& poly) {
    std::cout << '[';
    for (int i = 0; i <= N; ++i) {
        if (i != 0)
            std::cout << ',';
        std::cout << int(poly[i]);
    }
    std::cout << "]\n";
}

template<int N>
void record_linear(const Poly<N>& source, std::vector<Poly<N - 1>>& outputs) {
    for (int root : {-1, 1}) {
        Poly<N - 1> q{};
        int value = 0;
        for (int i = 0; i < N; ++i) {
            value = root * value + source[i];
            q[i] = value;
        }
        if (root * value + source[N] == 0 && !has_linear_factor<N - 1>(q))
            outputs.push_back(canonical<N - 1>(q));
    }
}

void record_quadratic(const Poly<15>& source, std::vector<Poly<13>>& outputs) {
    int at_one = 0, at_minus_one = 0;
    for (int a : source) {
        at_one += a;
        at_minus_one = a - at_minus_one;
    }
    auto matches = [](int value, int divisor) {
        return !value ? !divisor : divisor && value % divisor == 0;
    };
    for (int t = -3; t <= 3; ++t) {
        for (int c : {-1, 1}) {
            if (!matches(at_one, 1 + t + c) || !matches(at_minus_one, 1 - t + c))
                continue;
            Poly<13> q{};
            int prev_prev = 0, prev = 0;
            for (int i = 0; i < 14; ++i) {
                const int value = source[i] - t * prev - c * prev_prev;
                q[i] = value;
                prev_prev = prev;
                prev = value;
            }
            if (t * prev + c * prev_prev == source[14] &&
                c * prev == source[15] && !has_linear_factor<13>(q))
                outputs.push_back(canonical<13>(q));
        }
    }
}

template<int N>
void print_distinct(std::vector<Poly<N>>& polynomials) {
    std::sort(polynomials.begin(), polynomials.end());
    const auto end = std::unique(polynomials.begin(), polynomials.end());
    for (auto i = polynomials.begin(); i != end; ++i)
        print<N>(*i);
}

int main(int argc, char** argv) {
    if (argc != 2)
        return 1;
    std::ios::sync_with_stdio(false);
    const int degree = std::atoi(argv[1]);
    if (degree == 15) {
        signed_canonical<15>([](const Poly<15>& p) {
            if (!has_linear_factor<15>(p))
                print<15>(p);
        });
    } else if (degree == 14) {
        std::vector<Poly<14>> all;
        signed_canonical<14>([&](const Poly<14>& p) {
            if (!has_linear_factor<14>(p))
                all.push_back(p);
        });
        signed_canonical<15>([&](const Poly<15>& p) { record_linear<15>(p, all); });
        print_distinct<14>(all);
    } else if (degree == 13) {
        std::vector<Poly<13>> all;
        signed_canonical<13>([&](const Poly<13>& p) {
            if (!has_linear_factor<13>(p))
                all.push_back(p);
        });
        signed_canonical<14>([&](const Poly<14>& p) { record_linear<14>(p, all); });
        signed_canonical<15>([&](const Poly<15>& p) { record_quadratic(p, all); });
        print_distinct<13>(all);
    } else {
        return 1;
    }
}
