"""Prepare a disjoint range of exact degree-eighteen GP checkpoints."""

from itertools import islice
from pathlib import Path
from subprocess import PIPE, Popen
import sys

from check_eighteen import BATCH, checkpoint_results

FIRST, LAST = map(int, sys.argv[1:])
assert 0 <= FIRST < LAST <= 1591
folder = Path(f'gp18-{FIRST:04}-{LAST:04}')
folder.mkdir(exist_ok=True)
with Popen(['./generate', '18'], stdout=PIPE) as generator:
    for index in range(LAST):
        rows = list(islice(generator.stdout, BATCH))
        assert rows
        if index < FIRST:
            continue
        checkpoint_results(folder, index, rows, exact_irreducibility=False)
        if (index + 1) % 10 == 0:
            print(f'GP checkpoint {index + 1} complete.', flush=True)
    if LAST != 1591:
        # The upper ranges process the rest of this independently checked stream.
        generator.stdout.close()
        generator.wait()
    else:
        assert not generator.stdout.read(1)
        assert generator.wait() == 0
print(f'Complete GP checkpoints for indices {FIRST} through {LAST-1}.', flush=True)
