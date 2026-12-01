"""Independently verify the recorded automorphism and paired-field identities."""

from ast import literal_eval
from collections import Counter
from itertools import product
import json
from pathlib import Path
import re
import sys

from field_arithmetic import symmetries
from resolve_cases import check_case, local_bound


EXPECTED = {
    15: (5114509, 867072, 755630, 47, 47, 0),
    16: (12778338, 3614123, 3181125, 135, 88, 2),
    17: (27499632, 10230037, 10226997, 84, 84, 0),
    18: (52110651, 52110651, 52108124, 41, 41, 1478),
}


def degree_eighteen_count():
    choices = (-1,0,1)
    even = Counter(map(sum, product(choices, repeat=8)))
    odd = Counter(map(sum, product(choices, repeat=9)))
    identity = sum(
        ec*oc for c in (-1,1) for e,ec in even.items() for o,oc in odd.items()
        if 1+c+e+o and 1+c+e-o
    )
    sign_change = sum(ec for c in (-1,1) for e,ec in even.items() if 1+c+e)
    fixed = [identity, sign_change]
    for negation in (False, True):
        count = 0
        for c, center in product((-1,1), choices):
            if center and c*(-1)**(9*negation) != 1:
                continue
            for prefix in product(choices,repeat=8):
                tail = tuple(c*a*(-1)**(negation*i)
                             for i,a in reversed(tuple(enumerate(prefix,1))))
                f = (1,*prefix,center,*tail,c)
                if sum(f) and sum(a*(-1)**i for i,a in enumerate(f)):
                    count += 1
        fixed.append(count)
    assert fixed == [208390009,11231,17955,23409]
    return sum(fixed)//4


def read_json_lines(path):
    if path.exists():
        yield from map(json.loads, path.read_text().splitlines())


def check_shortlist(degree):
    actual = {}
    path = Path(f'own{degree}.txt')
    if path.exists():
        for line in path.read_text().splitlines():
            bound, stab, value = line.split(maxsplit=2)
            f = tuple(literal_eval(value))
            assert f not in actual
            assert int(stab) == 1 + sum(f == h for h in symmetries(f))
            assert int(bound) == local_bound(f)
            actual[f] = int(bound)
    else:
        assert degree == 17
    count = len(actual)
    for record in read_json_lines(Path(f'own{degree}-cases.jsonl')):
        f = tuple(record['f'])
        assert record['f'] == record['g'] and actual.pop(f) == record['bound']
        verdict = check_case(record, True)
        assert verdict == record['status'] and verdict in ('dependent','torsion','reducible')
    assert not actual
    return count


def log_check(degree):
    log = Path(f'screen{degree}.log').read_text()
    numbers = []
    if degree != 18:
        total, = re.findall(r'total candidates (\d+)$', log, re.M)
        numbers.append(int(total))
    else:
        numbers.append(degree_eighteen_count())
    for pattern in [
        r'fresh candidates (\d+) (?:fresh irreducibles|nonzero discriminants) (\d+)',
        r'new pairs (\d+) squares (\d+)',
    ]:
        matches, = re.findall(rf'^{degree} {pattern}$', log, re.M)
        numbers.extend(map(int,matches))
    if degree == 18:
        assert numbers[0] == numbers[1]
    expected_sources = {15: [1054827,2760075], 16: [3033304,5344377]}
    if degree in expected_sources:
        previous, = re.findall(r'previous irreducible counts (\[[^\n]+\])', log)
        assert literal_eval(previous) == expected_sources[degree]
    pairs = set()
    for line in log.splitlines():
        if line.startswith('pair '):
            f,g,_,_ = literal_eval(line[5:])
            assert (f,g) not in pairs
            pairs.add((f,g))
    assert len(pairs) == numbers[-2]-numbers[-1]
    for record in read_json_lines(Path(f'pair{degree}-cases.jsonl')):
        pairs.remove((tuple(record['f']),tuple(record['g'])))
        assert record['status'] == check_case(record, False) == 'dependent'
    assert not pairs
    return numbers


def check(degree):
    stats = (*log_check(degree), check_shortlist(degree))
    if degree in EXPECTED:
        assert stats == EXPECTED[degree]
    print(f'Field degree {degree}, all listed cases verified: {stats}')


if __name__ == '__main__':
    for d in map(int,sys.argv[1:]):
        check(d)
