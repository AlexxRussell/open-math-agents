"""Sample-check generation provenance and exact discriminant keys."""

from itertools import islice

from check_eighteen import OLDER, PREVIOUS, old_square_class
from check_sample import find_signed_multiple
from field_arithmetic import canon, discriminant


def check_provenance():
    for degree in (15, 16, 17):
        old_sources = [(PREVIOUS, 17, degree != 17)]
        if degree != 17:
            old_sources.append((OLDER,16,False))
        seen = set()
        for folder, highest_source, fresh_only in old_sources:
            count = 0
            for partition in range(0,127,11):
                name = folder / f'shards-{degree}' / f'fields-{partition:03}.txt'
                with name.open('rb') as handle:
                    rows = list(islice(handle, 17*partition, 17*partition+2))
                for row in rows:
                    key, D, _, value = row.split()
                    f = tuple(map(int, value[1:-1].split(b',')))
                    assert f == canon(f) and len(f) == degree+1
                    assert int(D) == discriminant(f)
                    assert int(key) == old_square_class(int(D))
                    assert int(key) % 127 == partition
                    allowed = [k for k in range(highest_source-degree+1)
                               if find_signed_multiple(f,k) is not None]
                    assert allowed
                    if fresh_only:
                        assert allowed == [highest_source-degree]
                    assert f not in seen
                    seen.add(f)
                    count += 1
            assert count > 0
            print(f'{count} degree-{degree} provenance samples from source degree {highest_source} passed.')


if __name__ == '__main__':
    check_provenance()
