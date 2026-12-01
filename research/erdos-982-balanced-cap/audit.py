"""Serial kernel audit of the exact 4+4+4 balanced-cap refutation in bounded modules."""
from argparse import ArgumentParser
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

parser = ArgumentParser()
parser.add_argument('--work', type=Path, required=True)
parser.add_argument('--dependencies', type=Path, required=True)
lean_binary = 'lean'
parser.add_argument('--wall', type=int, default=1800)
parser.add_argument('--input-chunk', type=int, default=24)
parser.add_argument('--learned-chunk', type=int, default=256)
parser.add_argument('--grade', type=int, default=4)
args = parser.parse_args()
root = args.work.resolve()
assert 1 <= args.wall <= 1800
assert args.input_chunk > 0 and args.learned_chunk > 0 and args.grade > 0
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join((str(root), str(args.dependencies.resolve()), env['LEAN_PATH']))
target = 'OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H4'
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
started = time.monotonic()
report_path = root / 'full-audit-report.json'
journal_path = root / 'full-audit.journal'
state = {
    'status': 'running',
    'target': target,
    'start_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'total_wall_seconds_limit': args.wall,
    'lean_allocator_limit_mb': 6144,
    'base_sha256': {},
    'completed': {'Input': [], 'Learned': []},
    'axioms': None,
}


def note(message):
    with journal_path.open('a') as journal:
        journal.write(f'{time.monotonic()-started:.2f} {message}\n')
    print(message, flush=True)


def save():
    state['elapsed_seconds'] = round(time.monotonic()-started, 2)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    state['peak_child_rss_bytes'] = peak if sys.platform == 'darwin' else 1024 * peak
    temp = report_path.with_suffix('.tmp')
    temp.write_text(json.dumps(state, indent=2)+'\n')
    temp.replace(report_path)


def check(name):
    src = root / (name + '.lean')
    dest = root / (name + '.olean')
    log = root / (name + '.audit.log')
    remaining = args.wall - (time.monotonic()-started)
    if remaining <= 0:
        raise TimeoutError('total audit time limit reached')
    if dest.exists():
        dest.unlink()
    with log.open('wb') as out:
        proc = subprocess.run([str(lean_binary), '-M', '6144', '--root=' + str(root),
                               '-o', str(dest), str(src)],
                              timeout=remaining, stdout=out, stderr=subprocess.STDOUT, env=env)
    text = log.read_text(errors='replace')
    if proc.returncode or re.search(r'(^|:)[0-9]+:[0-9]+: error', text, re.M):
        if 'lean::memory_exception' in text:
            return None
        raise RuntimeError(f'Lean rejected {name} in {log}')
    assert dest.is_file()
    return text


def splice(names):
    if len(names) == 1:
        return names[0]
    middle = len(names)//2
    return f'(join {splice(names[:middle])} {splice(names[middle:])})'


def batch(kind, start, end):
    is_input = kind == 'Input'
    module = f'RupAudit{kind}{start:05d}_{end:05d}'
    ns = 'OMAProof.BalancedCaps982.' + module
    checker = 'checkInput' if is_input else 'checkRow'
    lines = [f'import {"RupCore" if is_input else "RupShared"}',
             '', '/-! A bounded interval of the checked balanced-cap certificate. -/', '',
             f'namespace {ns}', '']
    pairs = [(i, min(i+args.grade,end)) for i in range(start,end,args.grade)]
    for i, j in pairs:
        lines.extend(['set_option maxRecDepth 30000 in', 'set_option maxHeartbeats 0 in',
                      f'private theorem p{i} : Checked {checker} {i} {j} :=',
                      f'  checkRange {i} {j-i} (by decide +kernel)'])
    lines += [f'theorem interval : Checked {checker} {start} {end} :=',
              '  ' + splice([f'p{i}' for i,_ in pairs]), '', f'end {ns}', '']
    (root / (module+'.lean')).write_text('\n'.join(lines))
    if check(module) is None:
        note(f'CAP {module}')
        if end-start <= 1:
            raise RuntimeError(f'single-row check {module} hit the project memory limit')
        mid = (start+end)//2
        batch(kind,start,mid)
        batch(kind,mid,end)
    else:
        state['completed'][kind].append([start,end,module])
        save()
        note(f'CHECKED {module}')


def run():
    save()
    for name in ('RupData', 'RupLogic', 'RupShared', 'RupCore'):
        state['base_sha256'][name] = hashlib.sha256((root/(name+'.lean')).read_bytes()).hexdigest()
        if check(name) is None:
            raise RuntimeError(f'{name} hit the memory cap')
        note('CHECKED '+name)
    for kind, a, z, size in (('Learned',3887,10423,args.learned_chunk), ('Input',0,3887,args.input_chunk)):
        for start in range(a,z,size):
            batch(kind,start,min(z,start+size))
        ranges = state['completed'][kind]
        assert [ranges[0][0],ranges[-1][1]] == [a,z]
        assert all(i[1]==j[0] for i,j in zip(ranges,ranges[1:]))

    modules = [m for kind in ('Learned','Input') for _,_,m in state['completed'][kind]]
    text = '\n'.join(['import RupCore'] + [f'import {m}' for m in modules])
    text += '\n\n/-! Exact checked unsatisfiability of the balanced-cap reduction. -/\n\n'
    text += 'open OMAProof.BalancedCaps982\n\n'
    terms = {}
    for kind, f, lo, hi in (('Input','checkInput',0,3887), ('Learned','checkRow',3887,10423)):
        row_terms = [f'{m}.interval' for _,_,m in state['completed'][kind]]
        term = 'has'+kind
        text += f'private theorem {term} : Checked {f} {lo} {hi} :=\n  {splice(row_terms)}\n\n'
        terms[kind] = term
    text += f'theorem OMA.solution : {target} := checked {terms["Input"]} {terms["Learned"]}\n'
    text += f'\nexample : _root_.{target} := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n'
    (root/'RupComplete.lean').write_text(text)
    out = check('RupComplete')
    if out is None:
        raise RuntimeError('final exact target audit hit the memory limit')
    m = re.search(r"'OMA\.solution' depends on axioms: \[(.*?)\]",out,re.S)
    trail = {x.strip() for x in m.group(1).split(',') if x.strip()} if m else set()
    if (not m and "'OMA.solution' does not depend on any axioms" not in out) or trail-allowed_axioms:
        raise RuntimeError('final exact target proof failed the axiom audit')
    state['axioms'] = sorted(trail)
    state['status'] = 'kernel-checked'
    note('CHECKED exact H4 type and axioms '+', '.join(sorted(trail)))


try:
    run()
except (TimeoutError,subprocess.TimeoutExpired) as e:
    state.update(status='timed-out',reason=str(e))
except KeyboardInterrupt:
    state.update(status='interrupted',reason='operator interrupt')
except Exception as e:
    state.update(status='rejected',reason=str(e))
finally:
    state['finish_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    save()
    print('FINAL ' + json.dumps({k:v for k,v in state.items() if k!='completed'}),flush=True)
raise SystemExit(0 if state['status']=='kernel-checked' else 1)
