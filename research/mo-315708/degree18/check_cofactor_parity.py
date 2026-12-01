"""Probe generator completeness against independent exact factorization."""

from ast import literal_eval
from os import environ
from pathlib import Path
import random
from subprocess import run
from tempfile import TemporaryDirectory

rng = random.Random(20261201)
sources = [[1] + [rng.choice((-1, 0, 1)) for _ in range(17)] + [rng.choice((-1, 1))]
           for _ in range(8192)]
source = """
v=readvec("PARITY_FILE");
for(i=1,#v,m=factor(Pol(v[i]));for(j=1,matsize(m)[1],f=m[j,1]; if(poldegree(f)>=15 && poldegree(f)<=17,print(i,"|",Vec(f)))));
quit()
"""
with TemporaryDirectory() as temporary:
    sample = Path(temporary) / 'signed-sources.gp'
    sample.write_text(''.join(f'{poly}\n' for poly in sources))
    result = run([environ.get('LTS_PARI_GP', 'gp'), '-fq', '-s', '67108864'],
                 input=source.replace('PARITY_FILE', str(sample)),
                 text=True, capture_output=True, check=True)
assert not result.stderr
fixtures = []
for line in result.stdout.splitlines():
    left, right = line.split('|')
    f = literal_eval(right)
    fixtures.append(' '.join(map(str, [len(f)-1, *sources[int(left)-1], *f])))
run(['./parity_probe'], input='\n'.join(fixtures) + '\n', text=True, check=True)
