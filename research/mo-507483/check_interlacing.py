"""Certify the order of roots by rational Sturm counts on common intervals."""

from fractions import Fraction
from math import gcd, lcm, prod


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def derivative(poly):
    return trim([i * value for i, value in enumerate(poly)][1:])


def remainder(poly, divisor):
    poly = poly.copy()
    while len(poly) >= len(divisor):
        factor = Fraction(poly[-1], divisor[-1])
        offset = len(poly) - len(divisor)
        for i, value in enumerate(divisor):
            poly[offset + i] -= factor * value
        trim(poly)
    return poly


def integer_rescale(poly):
    scale = lcm(*(value.denominator for value in poly))
    integers = [int(value * scale) for value in poly]
    common = gcd(*integers)
    return [value // common for value in integers]


def sturm_sequence(poly):
    while poly[0] == 0:
        poly = poly[1:]
    assert poly[0] and sum(poly)
    sequence = [poly]
    if len(poly) > 1:
        sequence.append(derivative(poly))
        while rest := remainder(*sequence[-2:]):
            sequence.append(integer_rescale([-value for value in rest]))
    assert len(sequence[-1]) == 1
    return sequence


def horner(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def variations(sequence, x):
    signs = [value > 0 for poly in sequence if (value := horner(poly, x))]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def response_poly(rates, scale, order):
    poly = [Fraction(0)] * (int(scale * max(rates)) + 1)
    poly[0] = int(order == 0)
    for rate in rates:
        exponent = scale * rate
        assert exponent.denominator == 1
        residue = -2 * prod((other + rate) / (other - rate)
                            for other in rates if other != rate)
        poly[int(exponent)] = residue * (-rate) ** order
    return integer_rescale(poly)


def root_order(first, second, order):
    first = list(map(Fraction, first))
    second = list(map(Fraction, second))
    scale = lcm(*(rate.denominator for rate in first + second))
    sequences = [sturm_sequence(response_poly(rates, scale, order))
                 for rates in (first, second)]

    def signs_at(x):
        return [variations(sequence, x) for sequence in sequences]

    def isolate(left, right, left_signs, right_signs, depth=0):
        counts = [a - b for a, b in zip(left_signs, right_signs)]
        if sum(counts) <= 1:
            return [i for i, count in enumerate(counts) if count]
        assert depth < 100
        mid = (left + right) / 2
        while any(not horner(sequence[0], mid) for sequence in sequences):
            mid = (left + mid) / 2
        mid_signs = signs_at(mid)
        return (isolate(left, mid, left_signs, mid_signs, depth + 1) +
                isolate(mid, right, mid_signs, right_signs, depth + 1))

    # Increasing polynomial variable corresponds to decreasing time.
    return isolate(Fraction(0), Fraction(1), signs_at(0), signs_at(1))[::-1]


if __name__ == '__main__':
    reciprocal_rates = [Fraction(1, j) for j in range(1, 6)]
    nested_pairs = [(reciprocal_rates[:n], reciprocal_rates[:n + 1])
                    for n in range(1, 5)]
    nested_pairs += [([2, 5, 9], [2, 5, 9, 4]), ([1, 3], [1, 3, 7])]
    rate_changes = [([2, 4], [5, 4]), ([1, 6, 5], [3, 6, 5]),
                    ([2, 4, 9, 5], [2, 4, 9, 15]),
                    (reciprocal_rates, [*reciprocal_rates[:-1], Fraction(2, 5)])]
    checks = 0
    for order in (0, 1, 2, 5):
        for first, second in nested_pairs:
            count = len(first) - int(order > 0)
            assert root_order(first, second, order) == [1, 0] * count + [1]
            checks += 1
        for first, second in rate_changes:
            count = len(first) - int(order > 0)
            assert root_order(first, second, order) == [1, 0] * count
            checks += 1
    print(f'{checks} exact interlacing and root-motion checks passed')
