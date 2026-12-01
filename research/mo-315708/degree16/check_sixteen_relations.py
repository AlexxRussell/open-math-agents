"""Verify the surviving identities and the degree-sixteen automorphism shortlist."""

from ast import literal_eval
from collections import Counter
from itertools import product
import json
from pathlib import Path
import re

from check_exact_nine import remainder, root_count, symmetries
from check_fifteen import checkpoint_results
from check_fifteen_relations import check_relation


# Candidates, irreducibles, fresh candidates, fresh irreducibles, fresh pairs, square pairs.
EXPECTED = {
    13: (565981, 495985, 95875, 80970, 26, 26),
    14: (1421450, 1263754, 409030, 352940, 63, 43),
    15: (3040607, 2760075, 1144808, 1001952, 44, 44),
    16: (5728867, 5344377, 5728867, 5344377, 29, 28),
}

EXCEPTION = (1, -1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1)
EXCEPTION_IMAGE = (1, 0, 1, 1, 1, 1, -1, 1, 0, 1, 1, 1, 1, 1, -1, -1)
ORDINARY_SHORTLIST = {
    (1, 0, -1, -1, 1, 0, -1, 0, 0, 0, -1, 0, 1, -1, -1, 0, 1): (157, 2, 2),
    (1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 1): (163, 2, 2),
    (1, 0, 0, 0, 1, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 1): (2, 1, 1),
    EXCEPTION: (19, 2, 1),
}
TORSION_PAIR = (
    (1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1),
    (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1),
)


def independent_candidate_count():
    even_sums = Counter(map(sum, product((-1, 0, 1), repeat=7)))
    odd_sums = Counter(map(sum, product((-1, 0, 1), repeat=8)))
    identity = sum(
        ec * oc
        for c in (-1, 1) for e, ec in even_sums.items() for o, oc in odd_sums.items()
        if 1 + c + e + o and 1 + c + e - o
    )
    negate = sum(ec for c in (-1, 1) for e, ec in even_sums.items() if 1 + c + e)
    reciprocal = negative_reciprocal = 0
    for front in product((-1, 0, 1), repeat=7):
        for c, middle in product((-1, 1), (-1, 0, 1)):
            if c == -1 and middle:
                continue
            for negative in (False, True):
                tail = tuple(c * a * (-1 if negative and i % 2 else 1)
                             for i, a in reversed(tuple(enumerate(front, 1))))
                f = (1, *front, middle, *tail, c)
                if sum(f) and sum(a * (-1)**i for i, a in enumerate(f)):
                    if negative:
                        negative_reciprocal += 1
                    else:
                        reciprocal += 1
    count, leftover = divmod(identity + negate + reciprocal + negative_reciprocal, 4)
    assert leftover == 0
    return count


def is_torsion_polynomial(f, order):
    return not any(remainder((1,) + (0,) * (order - 1) + (-1,), f))


def check_own_fields():
    rows = [tuple(map(int, line.split()))
            for line in Path('own16-replay.txt').read_text().splitlines()]
    assert len(rows) == 623
    polynomials = [row[2:] for row in rows]
    encoded = [('[' + ','.join(map(str, f)) + ']\n').encode() for f in polynomials]
    folder = Path('own-checkpoint')
    folder.mkdir(exist_ok=True)
    seen = set()
    cyclotomic = 0
    for row in checkpoint_results(folder, 0, encoded):
        index, D = map(int, row.split())
        f = polynomials[index - 1]
        if f in ORDINARY_SHORTLIST:
            assert f not in seen
            seen.add(f)
            p, count, stabilizer = ORDINARY_SHORTLIST[f]
            assert D % p and root_count(f, p) == count
            assert stabilizer == 1 + sum(f == g for g in symmetries(f))
        else:
            assert any(is_torsion_polynomial(f, n) for n in (32, 34, 40, 48, 60))
            cyclotomic += 1
    assert seen == set(ORDINARY_SHORTLIST) and cyclotomic == 5
    check_relation(dict(f=EXCEPTION, g=EXCEPTION, numerator=EXCEPTION_IMAGE,
                        denominator=2, relation=(3, 3, 1)))
    assert EXCEPTION_IMAGE != (2, 0)
    print('Degree-sixteen automorphism bounds and exceptional identity verified.')


def check_screen(degree):
    log = Path(f'screen{degree}.log').read_text()
    numbers = []
    for pattern in (
        'candidates (\\d+) irreducibles (\\d+)',
        'fresh candidates (\\d+) fresh irreducibles (\\d+)',
        'new pairs (\\d+) squares (\\d+)',
    ):
        matches = re.findall(rf'^{degree} {pattern}$', log, re.M)
        assert len(matches) == 1
        numbers.extend(map(int, matches[0]))
    assert tuple(numbers) == EXPECTED[degree]
    assert re.findall(rf'^{degree} exceptions (.*)$', log, re.M) == ['{}']
    pairs = set()
    for line in log.splitlines():
        if line.startswith('pair '):
            f, g, _, _ = literal_eval(line[5:])
            pairs.add((f, g))
    assert len(pairs) == numbers[-2] - numbers[-1]
    return pairs


def check():
    assert independent_candidate_count() == EXPECTED[16][0]
    assert not check_screen(13) and not check_screen(15)
    remaining = check_screen(14)
    for record in json.loads(Path('extra-relations.json').read_text()):
        remaining.remove(check_relation(record))
    assert not remaining
    assert check_screen(16) == {TORSION_PAIR}
    assert is_torsion_polynomial(TORSION_PAIR[0], 48)
    assert is_torsion_polynomial(TORSION_PAIR[1], 32)
    check_own_fields()
    print('All four screens and twenty remaining degree-fourteen identities verified.')


if __name__ == '__main__':
    check()
