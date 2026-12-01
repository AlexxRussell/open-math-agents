"""Run the degree-fourteen verification in bounded, resumable batches."""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path

from check_exact_fourteen import candidates, check_fields, discriminant, is_irreducible


CHUNK_SIZE = 8192
CERTIFICATES = (
    'nine', 'ten', 'eleven', 'twelve', 'thirteen', 'fourteen',
)


def source_digest():
    here = Path(__file__).resolve().parent
    digest = sha256()
    for name in CERTIFICATES:
        digest.update((here / f'check_exact_{name}.py').read_bytes())
    digest.update(Path(__file__).read_bytes())
    return digest.hexdigest()


def classify_chunk(task):
    degree, index, polynomials, directory, source = task
    path = directory / f'degree-{degree}-batch-{index:03}.json'
    signature = sha256((source + repr(polynomials)).encode('ascii')).hexdigest()
    if path.exists():
        record = json.loads(path.read_text())
        if record['signature'] == signature:
            return record['rows']

    rows = [(i, discriminant(f)) for i, f in enumerate(polynomials)
            if is_irreducible(f, degree)]
    temp = path.with_suffix('.partial')
    temp.write_text(json.dumps({'signature': signature, 'rows': rows}))
    temp.replace(path)
    return rows


def check(degree, directory, workers):
    polynomials = list(candidates(degree))
    print(f'Degree {degree}: generated {len(polynomials)} candidates.', flush=True)
    source = source_digest()
    tasks = [
        (degree, start // CHUNK_SIZE, polynomials[start:start + CHUNK_SIZE], directory, source)
        for start in range(0, len(polynomials), CHUNK_SIZE)
    ]

    def recover(shards):
        for chunk, rows in enumerate(shards):
            if (chunk + 1) % 5 == 0 or chunk + 1 == len(tasks):
                print(f'Degree {degree}: {chunk + 1}/{len(tasks)} batches.', flush=True)
            start = chunk * CHUNK_SIZE
            for i, D in rows:
                yield polynomials[start + i], D

    with ProcessPoolExecutor(max_workers=workers) as pool:
        check_fields(degree, len(polynomials), recover(pool.map(classify_chunk, tasks)))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='directory for the completed batches')
    parser.add_argument('--workers', type=int, choices=(1, 2, 3), default=3)
    parser.add_argument('--degree', type=int, choices=(13, 14), nargs='+', default=(13, 14))
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for degree in args.degree:
        check(degree, args.directory, args.workers)
