#define main field_enumerator_main
#include "generate.cpp"
#undef main

template<int R>
bool found(const Poly<18>& source, const Poly<R>& expected) {
    std::vector<Poly<R>> quotient;
    if constexpr (R == 15) record_cubic<18>(source, quotient);
    if constexpr (R == 16) record_quadratic<18>(source, quotient);
    if constexpr (R == 17) record_linear<18>(source, quotient);
    return std::find(quotient.begin(), quotient.end(), canonical<R>(expected)) != quotient.end();
}

template<int R>
bool read_and_check(const Poly<18>& source) {
    Poly<R> expected;
    for (int& c : expected)
        if (!(std::cin >> c)) return false;
    return found<R>(source, expected);
}

int main() {
    int degree;
    int counts[3][2]{};
    while (std::cin >> degree) {
        Poly<18> source;
        for (int& c : source)
            if (!(std::cin >> c)) return 1;
        int sum=0;
        for (int c : source) sum+=c;
        const Poly<18> canonical_source=canonical<18>(source);
        bool ok= degree==15 ? read_and_check<15>(canonical_source)
                 : degree==16 ? read_and_check<16>(canonical_source)
                 : degree==17 && read_and_check<17>(canonical_source);
        if (!ok) return 1;
        ++counts[degree-15][std::abs(sum)%2];
    }
    for (int degree=15; degree<=17; ++degree) {
        std::cout << degree << " even and odd evaluations "
                  << counts[degree-15][0] << ' ' << counts[degree-15][1] << '\n';
        if (!counts[degree-15][0]) return 1;
        // A linear cofactor forces one evaluation at ±1 to vanish.
        // The two evaluations have the same parity.
        if (degree < 17 && !counts[degree-15][1]) return 1;
        if (degree == 17 && counts[degree-15][1]) return 1;
    }
}
