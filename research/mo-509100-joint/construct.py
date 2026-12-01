"""Exact deterministic target ratios and periodic integers for MathOverflow 509100."""

from fractions import Fraction
from itertools import count, islice
from math import factorial
import argparse


def grid_bin(value, m):
    """Index the half-open bin containing the fractional part of a rational."""
    return ((value.numerator % value.denominator) * m) // value.denominator


def target_ratios():
    """Yield each target ratio, passing the current state between stages."""
    x = Fraction(2)
    for m in count(1):
        thresholds = [(k, ell) for k in range(1, m + 1) for ell in range(1, m + 1)]
        sums = [0] * len(thresholds)
        for _ in range(m**4):
            yield x
            current_bin = grid_bin(x, m)
            for i in range(m):
                for j in range(m):
                    y = 2 + Fraction(i, m) + Fraction(j, m) / x
                    next_bin = grid_bin(y, m)
                    product_bin = grid_bin(x * y, m)
                    # Each increment below is m² times its value in the proof.
                    delta = [
                        (k > current_bin) * (m*m*(ell > product_bin) - m*ell)
                        + ell * (m*(k > next_bin) - k)
                        for k, ell in thresholds
                    ]
                    if sum(a * b for a, b in zip(sums, delta)) <= 0:
                        break
                else:
                    continue
                break
            else:
                raise AssertionError("The centering identity guarantees a qualifying pair.")
            sums = [a + b for a, b in zip(sums, delta)]
            x = y


def periodic_integers(ratios):
    """Round successively upward in the required residue class."""
    values = [1]
    yield values[0]
    for n, ratio in enumerate(ratios, 1):
        j = n.bit_length() - 1
        modulus = factorial(j)
        ref = values[n % (1 << j)]
        target = ratio * values[-1]
        threshold = -(-target.numerator // target.denominator)
        value = threshold + (ref - threshold) % modulus
        values.append(value)
        yield value


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", type=int, help="number of sequence terms to print")
    parser.add_argument("--integers", action="store_true", help="print the rounded integers")
    args = parser.parse_args()
    if args.terms < 0:
        parser.error("terms must be nonnegative")
    seq = target_ratios()
    if args.integers:
        seq = periodic_integers(seq)
    for value in islice(seq, args.terms):
        print(value)
