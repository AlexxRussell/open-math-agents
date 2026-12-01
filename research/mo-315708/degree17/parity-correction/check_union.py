"""Cross-check corrected output against the original plus odd-source rows."""
from pathlib import Path


def records(path):
    rows = Path(path).read_bytes().splitlines()
    distinct = set(rows)
    assert len(rows) == len(distinct)
    return distinct


if __name__ == '__main__':
    original = records('original-13.txt')
    corrected = records('corrected-13.txt')
    odd = records('odd-candidates.txt')
    assert (len(original), len(corrected), len(odd)) == (649_457, 689_050, 66_024)
    assert corrected == original | odd
    print(f'{len(corrected)} full candidates = {len(original)} original + {len(odd-original)} new.')
