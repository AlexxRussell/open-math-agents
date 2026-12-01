"""Check the arithmetic identities left by the exact field and automorphism screens."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
import json
from math import gcd
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_exact_nine import primes_below, remainder, symmetries
from check_fifteen_relations import check_relation


EXPECTED = {
    13: (689050, 123069, 103536, 32, 32, 0),
    14: (1710724, 289274, 245670, 81, 41, 5),
    15: (4247437, 1206830, 1054827, 61, 61, 0),
    16: (9164215, 3435348, 3033304, 78, 49, 6),
    17: (17269595, 17269595, 16200252, 26, 26, 0),
}
LEGACY_DEGREE_THIRTEEN = (649457, 83476, 67157, 20, 20, 0)


def degree_seventeen_count():
    distributions = [Counter({0: 1})]
    for _ in range(16):
        next_distribution = Counter()
        for partial, count in distributions[-1].items():
            for coefficient in (-1, 0, 1):
                next_distribution[partial + coefficient] += count
        distributions.append(next_distribution)
    one = sum(distributions[16][-1 - constant] for constant in (-1, 1))
    both = sum(distributions[8][-constant] * distributions[8][-1]
               for constant in (-1, 1))
    count, leftover = divmod(2 * 3**16 - 2 * one + both, 4)
    assert leftover == 0
    return count


def p_adic_root_count(f, p):
    roots = 0
    for a in range(1, p):
        value, derivative = 1, 0
        for c in f[1:]:
            derivative = (derivative * a + value) % p
            value = (value * a + c) % p
        if value == 0:
            if derivative == 0:
                return None
            roots += 1
    return roots


def automorphism_bound(f):
    bound = len(f) - 1
    for p in primes_below(168):
        count = p_adic_root_count(f, p)
        if count is not None:
            bound = gcd(bound, count)
    return bound


def check_torsion(f):
    degree = len(f) - 1
    assert any(not any(remainder((1,) + (0,) * (m - 1) + (-1,), f))
               for m in range(1, 2 * degree**2 + 1))


def load_pair_screen(degree, legacy_even):
    log = Path('screen13-complete.log' if degree == 13 and not legacy_even else f'screen{degree}.log').read_text()
    statistics = tuple(int(value) for pattern in (
        'total candidates (\\d+)',
        'fresh candidates (\\d+) fresh irreducibles (\\d+)',
        'new pairs (\\d+) squares (\\d+)',
    ) for result in re.finditer(rf'^{degree} {pattern}$', log, re.M)
      for value in result.groups())
    assert len(statistics) == 5
    pairs = set()
    for line in log.splitlines():
        if line.startswith('pair '):
            f, g, _, _ = literal_eval(line[5:])
            pairs.add((f, g))
    assert len(pairs) == statistics[-2] - statistics[-1]
    return statistics, pairs


def load_shortlist(degree):
    exceptions = {}
    path = Path(f'own{degree}.txt')
    if not path.exists():
        assert degree in (13, 17)
        return exceptions
    for line in path.read_text().splitlines():
        bound, stabilizer, polynomial = line.split(maxsplit=2)
        f = tuple(literal_eval(polynomial))
        assert f not in exceptions
        assert int(stabilizer) == 1 + sum(f == g for g in symmetries(f))
        assert int(bound) == automorphism_bound(f)
        exceptions[f] = int(bound)
    return exceptions


def check_degree(degree, legacy_even):
    statistics, pairs = load_pair_screen(degree, legacy_even)
    exceptions = load_shortlist(degree)
    if degree == 17:
        assert statistics[0] == statistics[1] == degree_seventeen_count()
    expected = LEGACY_DEGREE_THIRTEEN if legacy_even else EXPECTED[degree]
    assert (*statistics, len(exceptions)) == expected
    data = json.loads(Path(f'extra{degree}.json').read_text())
    for record in data['automorphisms']:
        if 'torsion' in record:
            f = tuple(record['torsion'])
            del exceptions[f]
            check_torsion(f)
            continue
        f = tuple(record['polynomial'])
        bound = exceptions.pop(f)
        maps = set()
        for image in record['images']:
            assert check_relation(image) == (f, f)
            assert gcd(image['denominator'], *image['numerator']) == 1
            key = (tuple(image['numerator']), image['denominator'])
            assert key not in maps
            maps.add(key)
        assert len(maps) == bound
    assert not exceptions
    for record in data['pairs']:
        pairs.remove(check_relation(record))
    assert not pairs
    print(f'Every listed residual degree-{degree} identity verified.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('degrees', type=int, choices=range(13, 18), nargs='+')
    parser.add_argument('--legacy-even', action='store_true')
    args = parser.parse_args()
    if args.legacy_even and args.degrees != [13]:
        parser.error('--legacy-even is only used for degree 13')
    for degree in args.degrees:
        check_degree(degree, args.legacy_even)
