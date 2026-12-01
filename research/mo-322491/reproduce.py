"""Rebuild the exact square-gap theorem using an existing pinned dependency cache."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MODULES = (
    'OMAStatements/S_mo_322491',
    'OMAReductions/R_mo_322491_R1',
    'GeneralGapTelescoping',
    'ExactHoheiselBridge',
    'HoheiselPart1',
    'HoheiselPart2',
    'HoheiselPart3',
    'HoheiselPart4',
    'HoheiselPart5',
    'HoheiselPart6',
    'HoheiselPart7',
    'ExactPrimeSnakeSquareGap',
)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formal_conjectures', type=Path)
parser.add_argument('--bin', type=Path, help='directory containing the pinned lean and lake executables')
args = parser.parse_args()
checkout = args.formal_conjectures.resolve()
revision = subprocess.check_output(['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
if revision != PIN:
    raise SystemExit(f'Expected Formal Conjectures {PIN}, got {revision}')
lean, lake = 'lean', 'lake'
env = os.environ.copy()
if args.bin:
    binaries = args.bin.resolve()
    lean, lake = str(binaries / lean), str(binaries / lake)
    env['PATH'] = os.pathsep.join([str(binaries), env['PATH']])
dependencies = subprocess.check_output([lake, 'env', 'printenv', 'LEAN_PATH'],
    text=True, cwd=checkout, env=env).strip()
source_root = Path(__file__).resolve().parent / 'modules'
with tempfile.TemporaryDirectory(prefix='prime-snake-lean-') as directory:
    builds = Path(directory)
    env['LEAN_PATH'] = os.pathsep.join([str(builds), dependencies])
    for name in MODULES:
        source = source_root / f'{name}.lean'
        output = builds / f'{name}.olean'
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f'Checking {name}', flush=True)
        command = [lean, '-M6144', '-j', '1', '-DElab.async=false',
            '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-Dpp.unicode.fun=true',
            f'--root={source_root}', '-o', str(output), str(source)]
        subprocess.run(command, check=True, timeout=1800, env=env, cwd=checkout)
