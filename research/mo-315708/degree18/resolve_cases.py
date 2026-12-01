"""Recover and verify exact rational identities for the remaining field cases."""

from ast import literal_eval
import json
from math import gcd
from os import environ
from pathlib import Path
from subprocess import run
import sys

from field_arithmetic import compose_remainder, multiply, primes_below, remainder, symmetries


GP = environ.get('LTS_PARI_GP', 'gp')
PRIMES = primes_below(168)
MAP_SOURCE = Path(__file__).with_name('locate_maps.gp').read_text()


def local_bound(f):
    degree = len(f) - 1
    bound = degree
    for p in PRIMES:
        roots = 0
        for a in range(1, p):
            value, derivative = 1, 0
            for c in f[1:]:
                derivative = (derivative*a + value) % p
                value = (value*a + c) % p
            if value == 0:
                if not derivative:
                    break
                roots += 1
        else:
            bound = gcd(bound, roots)
    return bound


def locate_maps(f, g, own):
    presentation = MAP_SOURCE + f'\nshow_maps(Pol({list(f)}),Pol({list(g)}),{int(own)});\nquit()\n'
    result = run([GP, '-fq', '-s', '67108864'], input=presentation,
                 capture_output=True, text=True, timeout=90)
    if result.returncode or result.stderr:
        raise RuntimeError((f,g,result.stderr))
    header, *lines = result.stdout.splitlines()
    if header.startswith('REDUCIBLE|'):
        return {'f': f, 'g': g, 'factor': literal_eval(header.split('|')[1])}
    if header.startswith('TORSION|'):
        return {'f': f, 'g': g, 'torsion': int(header.split('|')[1])}
    if header == 'NO_MAP':
        return {'f': f, 'g': g, 'no_map': True}
    prefix, length = header.split('|')
    assert prefix == 'COUNT' and int(length) == len(lines)
    maps = []
    for line in lines:
        prefix, den, num, relation = line.split('|')
        assert prefix == 'MAP'
        maps.append({'num': literal_eval(num), 'den': int(den),
                     'relation': literal_eval(relation)})
    return {'f': f, 'g': g, 'maps': maps}


def verify_torsion(f, order):
    assert order > 0
    assert not any(remainder((1,) + (0,) * (order-1) + (-1,), f))


def verify_map(f, g, image):
    num, den = image['num'], image['den']
    assert den > 0 and num[0] and 0 < len(num) < len(g)
    assert gcd(den, *num) == 1
    assert not any(compose_remainder(tuple(c*den**i for i,c in enumerate(f)), num, g))
    if not image['relation']:
        return False
    k, n, sign = image['relation']
    assert k and n > 0 and sign in (-1,1)
    power = [1]
    for _ in range(abs(k)):
        power = remainder(multiply(power, num),g)
    if k < 0:
        power = remainder(power + [0] * n,g)
        n = 0
    if len(power) <= n:
        power = [0] * (n+1-len(power)) + power
    power[-n-1] -= sign*den**abs(k)
    assert not any(power)
    return True


def check_case(record, own):
    f, g = record['f'], record['g']
    if 'factor' in record:
        h = record['factor']
        assert h[0] == 1 and 1 < len(h) < len(f)
        assert not any(remainder(f, h))
        return 'reducible'
    if 'torsion' in record:
        verify_torsion(f, record['torsion'])
        return 'torsion'
    if record.get('no_map'):
        return 'no isomorphism'
    maps = record['maps']
    exact = [verify_map(f,g,m) for m in maps]
    assert len({(tuple(m['num']),m['den']) for m in maps}) == len(maps)
    if not all(exact):
        return 'power relation unknown'
    if own and len(maps) != record['bound']:
        return 'automorphism bound needs sharpening'
    return 'dependent'


def own_cases(degree):
    path = Path(f'own{degree}.txt')
    if not path.exists():
        assert degree == 17
        return
    for line in path.read_text().splitlines():
        bound, stab, row = line.split(maxsplit=2)
        f = tuple(literal_eval(row))
        assert int(stab) == 1 + sum(f == h for h in symmetries(f))
        assert int(bound) == local_bound(f)
        record = locate_maps(f,f,True)
        record['bound'] = int(bound)
        yield record


def pair_cases(degree):
    for line in Path(f'screen{degree}.log').read_text().splitlines():
        if line.startswith('pair '):
            f,g,_,_ = literal_eval(line[5:])
            yield locate_maps(f,g,False)


def main(degree, mode):
    stream = own_cases(degree) if mode == 'own' else pair_cases(degree)
    for record in stream:
        record['status'] = check_case(record, mode == 'own')
        print(json.dumps(record, separators=(',',':')), flush=True)


if __name__ == '__main__':
    degree, mode = int(sys.argv[1]), sys.argv[2]
    assert mode in ('own','pair')
    main(degree, mode)
