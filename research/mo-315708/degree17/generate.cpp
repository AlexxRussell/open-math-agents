#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string_view>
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

bool odd_at_one(const Poly<17>& poly) {
    return std::accumulate(poly.begin(), poly.end(), 0) % 2 != 0;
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

bool matches_value(int value, int divisor) {
    return !value ? !divisor : divisor && value % divisor == 0;
}

template<int N>
void record_quadratic(const Poly<N>& source, std::vector<Poly<N - 2>>& outputs) {
    int at_one = 0, at_minus_one = 0;
    for (int a : source) {
        at_one += a;
        at_minus_one = a - at_minus_one;
    }
    for (int t = -3; t <= 3; ++t) {
        for (int c : {-1, 1}) {
            if (!matches_value(at_one, 1 + t + c) || !matches_value(at_minus_one, 1 - t + c))
                continue;
            Poly<N - 2> q{};
            int prev_prev = 0, prev = 0;
            for (int i = 0; i <= N - 2; ++i) {
                const int value = source[i] - t * prev - c * prev_prev;
                q[i] = value;
                prev_prev = prev;
                prev = value;
            }
            if (t * prev + c * prev_prev == source[N - 1] &&
                c * prev == source[N] && !has_linear_factor<N - 2>(q))
                outputs.push_back(canonical<N - 2>(q));
        }
    }
}


using Quartic = std::array<int, 4>;

auto quartic_options() {
    std::array<std::array<std::vector<Quartic>, 37>, 37> options{};
    for (int t = -7; t <= 7; ++t)
        for (int s = -23; s <= 23; ++s)
            for (int u = -7; u <= 7; ++u)
                for (int c : {-1, 1}) {
                    const int plus = 1 + t + s + u + c;
                    const int minus = 1 - t + s - u + c;
                    for (int a = -18; a <= 18; ++a)
                        for (int b = -18; b <= 18; ++b)
                            if ((a - b) % 2 == 0 && matches_value(a, plus) && matches_value(b, minus))
                                options[a + 18][b + 18].push_back({t, s, u, c});
                }
    return options;
}

void record_quartic(const Poly<17>& source, std::vector<Poly<13>>& outputs) {
    static const auto options = quartic_options();
    int at_one = 0, at_minus_one = 0, at_two = 0, at_minus_two = 0;
    for (int a : source) {
        at_one += a;
        at_minus_one = a - at_minus_one;
        at_two = a + 2 * at_two;
        at_minus_two = a - 2 * at_minus_two;
    }
    for (const auto& qfactor : options[at_one + 18][at_minus_one + 18]) {
        const auto [t, s, u, c] = qfactor;
        const int two = 16 + 8 * t + 4 * s + 2 * u + c;
        const int minus_two = 16 - 8 * t + 4 * s - 2 * u + c;
        if (!two || !minus_two || at_two % two || at_minus_two % minus_two)
            continue;
        Poly<13> quotient{};
        bool bounded = true;
        for (int i = 0; i <= 17; ++i) {
            const int value = source[i]
                            - (i >= 1 && i - 1 <= 13 ? t * quotient[i - 1] : 0)
                            - (i >= 2 && i - 2 <= 13 ? s * quotient[i - 2] : 0)
                            - (i >= 3 && i - 3 <= 13 ? u * quotient[i - 3] : 0)
                            - (i >= 4 && i - 4 <= 13 ? c * quotient[i - 4] : 0);
            // All genuine quotients have coefficients of absolute value below 3^13.
            if (value <= -1594323 || value >= 1594323 || (i > 13 && value != 0)) {
                bounded = false;
                break;
            }
            if (i <= 13)
                quotient[i] = value;
        }
        if (bounded && !has_linear_factor<13>(quotient))
            outputs.push_back(canonical<13>(quotient));
    }
}

using Cubic = std::array<int, 3>;

template<int N>
auto cubic_options() {
    std::array<std::array<std::vector<Cubic>, 2 * N + 3>, 2 * N + 3> options;
    for (int at_one = -N - 1; at_one <= N + 1; ++at_one)
        for (int at_minus_one = -N - 1; at_minus_one <= N + 1; ++at_minus_one)
            for (int t = -5; t <= 5; ++t)
                for (int s = -11; s <= 11; ++s)
                    for (int c : {-1, 1})
                        if (matches_value(at_one, 1 + t + s + c) &&
                            matches_value(at_minus_one, -1 + t - s + c))
                            options[at_one + N + 1][at_minus_one + N + 1].push_back({t, s, c});
    return options;
}

template<int N>
void record_cubic(const Poly<N>& source, std::vector<Poly<N - 3>>& outputs) {
    static const auto options = cubic_options<N>();
    int at_one = 0, at_minus_one = 0, at_two = 0, at_minus_two = 0;
    for (int c : source) {
        at_one += c;
        at_minus_one = c - at_minus_one;
        at_two = c + 2 * at_two;
        at_minus_two = c - 2 * at_minus_two;
    }
    for (const auto& cubic : options[at_one + N + 1][at_minus_one + N + 1]) {
        const auto [t, s, c] = cubic;
        const int two = 8 + 4 * t + 2 * s + c;
        const int minus_two = -8 + 4 * t - 2 * s + c;
        if (!two || !minus_two || at_two % two || at_minus_two % minus_two)
            continue;
        Poly<N - 3> q{};
        int r0 = 0, r1 = 0, r2 = 0;
        bool bounded = true;
        for (int i = 0; i <= N - 3; ++i) {
            const int value = source[i] - t * r0 - s * r1 - c * r2;
            // The coefficients of a genuine quotient have absolute value below 3^14.
            if (value <= -4782969 || value >= 4782969) {
                bounded = false;
                break;
            }
            q[i] = value;
            r2 = r1;
            r1 = r0;
            r0 = value;
        }
        if (bounded && t * r0 + s * r1 + c * r2 == source[N - 2] &&
            s * r0 + c * r1 == source[N - 1] && c * r0 == source[N] &&
            !has_linear_factor<N - 3>(q))
            outputs.push_back(canonical<N - 3>(q));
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
    const std::string_view mode(argv[1]);
    if (mode == "13-odd") {
        std::vector<Poly<13>> all;
        std::size_t sources = 0;
        signed_canonical<17>([&](const Poly<17>& p) {
            if (odd_at_one(p)) {
                ++sources;
                record_quartic(p, all);
            }
        });
        if (sources != 10761680)
            return 1;
        print_distinct<13>(all);
        return 0;
    }
    const bool legacy_even = mode == "13-original";
    const int degree = legacy_even ? 13 : std::atoi(argv[1]);
    if (degree == 17) {
        signed_canonical<17>([](const Poly<17>& p) {
            if (!has_linear_factor<17>(p))
                print<17>(p);
        });
    } else if (degree == 16) {
        std::vector<Poly<16>> all;
        signed_canonical<16>([&](const Poly<16>& p) {
            if (!has_linear_factor<16>(p))
                all.push_back(p);
        });
        signed_canonical<17>([&](const Poly<17>& p) { record_linear<17>(p, all); });
        print_distinct<16>(all);
    } else if (degree == 15) {
        std::vector<Poly<15>> all;
        signed_canonical<15>([&](const Poly<15>& p) {
            if (!has_linear_factor<15>(p))
                all.push_back(p);
        });
        signed_canonical<16>([&](const Poly<16>& p) { record_linear<16>(p, all); });
        signed_canonical<17>([&](const Poly<17>& p) { record_quadratic<17>(p, all); });
        print_distinct<15>(all);
    } else if (degree == 14) {
        std::vector<Poly<14>> all;
        signed_canonical<14>([&](const Poly<14>& p) {
            if (!has_linear_factor<14>(p))
                all.push_back(p);
        });
        signed_canonical<15>([&](const Poly<15>& p) { record_linear<15>(p, all); });
        signed_canonical<16>([&](const Poly<16>& p) { record_quadratic<16>(p, all); });
        signed_canonical<17>([&](const Poly<17>& p) { record_cubic<17>(p, all); });
        print_distinct<14>(all);
    } else if (degree == 13) {
        std::vector<Poly<13>> all;
        signed_canonical<13>([&](const Poly<13>& p) {
            if (!has_linear_factor<13>(p))
                all.push_back(p);
        });
        signed_canonical<14>([&](const Poly<14>& p) { record_linear<14>(p, all); });
        signed_canonical<15>([&](const Poly<15>& p) { record_quadratic<15>(p, all); });
        signed_canonical<16>([&](const Poly<16>& p) { record_cubic<16>(p, all); });
        signed_canonical<17>([&](const Poly<17>& p) {
            if (!legacy_even || !odd_at_one(p))
                record_quartic(p, all);
        });
        print_distinct<13>(all);
    } else {
        return 1;
    }
}
