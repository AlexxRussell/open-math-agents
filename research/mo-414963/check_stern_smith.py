"""Check the Stern matrix's exact quadratic identity and mod-two ranks."""

from argparse import ArgumentParser
from math import comb


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


def matrix(r: int) -> list[list[int]]:
    return [
        [
            choose(i, j)
            + choose(2 * r - i, j - i)
            + (choose(2 * r - i, j) if j < r else 0)
            for j in range(r + 1)
        ]
        for i in range(r + 1)
    ]


def determinant(entries: list[list[int]]) -> int:
    """Fraction-free elimination over the integers."""
    a = [row.copy() for row in entries]
    previous = 1
    sign = 1
    size = len(a)
    for k in range(size - 1):
        if a[k][k] == 0:
            pivot_row = next((i for i in range(k + 1, size) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def rank_mod_two(entries: list[list[int]]) -> int:
    pivots = {}
    for row in entries:
        bits = sum((entry & 1) << j for j, entry in enumerate(row))
        while bits:
            pivot = bits.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = bits
                break
            bits ^= pivots[pivot]
    return len(pivots)


def verify_exact(r: int, entries: list[list[int]]) -> None:
    signs = [(-1) ** j for j in range(r + 1)]
    signed_columns = [
        [signs[j] * entry for entry in entries[j]]
        for j in range(r + 1)
    ]
    signed_rows = list(zip(*signed_columns))
    for i, row in enumerate(signed_rows):
        for j, column in enumerate(signed_columns):
            square = sum(x * y for x, y in zip(row, column))
            assert square == row[j] + 2 * (i == j), (r, i, j)
    expected_sign = (-1) ** ((r + 1) // 2 + r - r // 3)
    assert determinant(entries) == expected_sign * 2 ** (r // 3 + 1), r
    assert rank_mod_two(entries) == r - r // 3, r


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exact", type=int, default=36, help="largest exact test parameter")
    parser.add_argument("--mod2", type=int, default=128, help="largest mod-two test parameter")
    args = parser.parse_args()
    if min(args.exact, args.mod2) < 0:
        parser.error("bounds must be nonnegative")
    for r in range(max(args.exact, args.mod2) + 1):
        entries = matrix(r)
        if r <= args.exact:
            verify_exact(r, entries)
        elif r <= args.mod2:
            assert rank_mod_two(entries) == r - r // 3, r
    print(f"Exact determinant, quadratic identity and Smith factors verified for 0 <= r <= {args.exact}.")
    print(f"Mod-two ranks verified for 0 <= r <= {max(args.exact, args.mod2)}.")


if __name__ == "__main__":
    main()
