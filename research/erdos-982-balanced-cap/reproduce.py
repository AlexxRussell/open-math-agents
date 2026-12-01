"""Rebuild the exact dependencies in a new directory and run the Lean audit."""
from argparse import ArgumentParser
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

FC_REV = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
OMA_REV = '5eb1973eae6feb75ec6bbc6dce457d39b2b52078'
PREFIX = 'Erdos982.erdos_982.'
REDUCTIONS = {
    'R1': '8a344f0d773ae96c488b41c61176dccef71cfa9fb4f1241d212cce5effa6cfef',
    'R1.H2.R1': '139fea4c77157cb3a921bdd61195d7bb6741036f133bd16ecd2f2e23e2610c94',
    'R1.H2.R1.H1.R1': '1e527ec26cf5c3accb4d80484cb03e8b8325ce4a858565a5e1ca0e0ebda3edb1',
}
IMPORT = re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+([^\s]+)', re.M)

src = Path(__file__).resolve().parent
parser = ArgumentParser()
parser.add_argument('--oma', type=Path, required=True, help='Open Math Agents checkout')
parser.add_argument('--work', type=Path, required=True, help='new build directory')
parser.add_argument('--input-chunk', type=int, default=24)
parser.add_argument('--learned-chunk', type=int, default=256)
parser.add_argument('--dependency-memory-mib', type=int, default=8192,
                    help='Lean allocator limit for rebuilding the pinned dependencies')
args = parser.parse_args()
fc = Path.cwd()
work = args.work.resolve()
deps = work / 'dependencies'
rev = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
if rev != FC_REV:
    raise SystemExit(f'run from Formal Conjectures at {FC_REV}. Found {rev}')
source_dirs = ['FormalConjectures', 'FormalConjecturesUtil', 'FormalConjecturesForMathlib',
               'FormalConjecturesForMathlib.lean', 'FormalConjecturesUtil.lean', 'lake-manifest.json']
if subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *source_dirs]).returncode:
    raise SystemExit('use the pinned Formal Conjectures sources and dependency manifest')
version = subprocess.check_output(['lean', '--version'], text=True)
if not version.startswith('Lean (version 4.33.1,'):
    raise SystemExit('the audit needs Lean 4.33.1')
deps.mkdir(parents=True)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join((str(deps), env['LEAN_PATH']))
seen = set()


def compile_one(p, output, source_root, *, historical_reduction=False):
    output.parent.mkdir(parents=True, exist_ok=True)
    implicit = 'true' if historical_reduction else 'false'
    subprocess.run(['lean', '-M', str(args.dependency_memory_mib),
                    '-Dpp.unicode.fun=true', f'-DautoImplicit={implicit}',
                    f'-DrelaxedAutoImplicit={implicit}', '--root='+str(source_root),
                    '-o', str(output), str(p)], check=True, timeout=1200, env=env)


def build_fc(module):
    if module in seen:
        return
    rel = Path(*module.replace('«', '').replace('»', '').split('.'))
    source = fc / rel.with_suffix('.lean')
    if not source.is_file():
        return
    seen.add(module)
    for child in IMPORT.findall(source.read_text()):
        build_fc(child)
    print('building', module, flush=True)
    compile_one(source, deps / rel.with_suffix('.olean'), fc)


build_fc('FormalConjectures.ErdosProblems.«982»')
for key, digest in REDUCTIONS.items():
    pid = PREFIX+key
    raw = subprocess.check_output(['git','-C',str(args.oma.resolve()),'show',
                                   OMA_REV+':reductions/'+pid+'.lean'])
    if hashlib.sha256(raw).hexdigest() != digest:
        raise SystemExit(f'wrong source for {pid}')
    lean_file = deps / 'OMAReductions' / ('R_'+pid.replace('.','_')+'.lean')
    lean_file.parent.mkdir(parents=True, exist_ok=True)
    lean_file.write_bytes(raw)
    print('building', pid, flush=True)
    compile_one(lean_file, lean_file.with_suffix('.olean'), deps, historical_reduction=True)

for name in ('RupLogic.lean', 'RupCore.lean', 'RupShared.lean'):
    shutil.copyfile(src / name, work / name)
subprocess.run([sys.executable, str(src / 'generate_data.py'), str(work / 'RupData.lean')], check=True)
subprocess.run([sys.executable, str(src / 'audit.py'), '--work', str(work),
                '--dependencies', str(deps), '--input-chunk', str(args.input_chunk),
                '--learned-chunk', str(args.learned_chunk)], check=True, env=env)
