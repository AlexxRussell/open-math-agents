"""Merge completed, disjoint GP shards after their writing processes stop."""

from pathlib import Path

target = Path('shards-18')
target.mkdir(exist_ok=True)
merged = 0
for path in sorted(Path('.').glob('gp18-*/checkpoint-*.txt')):
    into = target / path.name
    if into.exists():
        assert path.read_bytes() == into.read_bytes(), path
    else:
        into.hardlink_to(path)
        merged += 1
print(f'Merged {merged} complete degree-eighteen GP checkpoints.')
