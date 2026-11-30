"""Generate the indexed Lean certificate from the accompanying corpus."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import json

root = Path(__file__).resolve().parent
parser = ArgumentParser()
parser.add_argument('output', type=Path)
args = parser.parse_args()

data = json.loads(gzip.decompress((root / 'certificate.json.gz').read_bytes()))
rows = data['input'] + [c for c,_ in data['learned']]
hint_rows = [h for _,h in data['learned']]
shapes = data['shape_codes']
assert len(rows) == 10423 and len(shapes) == 3887
freq = Counter(abs(v) for row in rows for v in row)
var = {v:i for i,(v,_) in enumerate(freq.most_common())}

def lookup_table(name, packed, leaf=16, source_size=6000):
    out=[]
    def format_tree(i,d):
        if i>=len(packed):return '.leaf []'
        if d==0:
            return '.leaf [' + ','.join(map(hex,packed[i:i+leaf])) + ']'
        step=(leaf//2)<<d
        return '.branch ('+format_tree(i,d-1)+') ('+format_tree(i+step,d-1)+')'
    def top(i,d):
        if i>=len(packed):return '.leaf []'
        count=leaf<<d
        if count<=128:
            tree=format_tree(i,d)
            if len(tree)<=source_size or d==0:
                nm=f'{name}{i}'
                out.append(f'set_option maxRecDepth 1500 in\nset_option maxHeartbeats 0 in\nprivate def {nm} : Table := {tree}\n')
                return nm
        step=(leaf//2)<<d
        return '.branch ('+top(i,d-1)+') ('+top(i+step,d-1)+')'
    d=((len(packed)-1)//leaf).bit_length()
    last=top(0,d)
    out.append(f'private def {name} (i : Nat) : Nat := Table.at ({last}) {d+leaf.bit_length()-2} i\n')
    return ''.join(out)

def code(xs, base=4096):
    i=1
    for x in reversed(xs):
        assert 0<=x<base
        i=i*base+x
    return i
packed = [code([2*var[abs(v)]+(v<0) for v in row]) for row in rows]
hint_words = [code(row,16384) for row in hint_rows]
s = 'import Lean\n\nnamespace OMAProof.BalancedCaps982.Data\nprivate def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=\n  match n with\n  | 0 => f 0\n  | k+1 => f (k+1)\n\nprivate inductive Table where\n  | leaf (payload : List Nat)\n  | branch (lo hi : Table)\n\nprivate def Table.at : Table → Nat → Nat → Nat\n  | .leaf xs, _, i => xs[i]?.getD 0\n  | .branch lo hi, depth, i =>\n    let divisor := 2 ^ depth\n    if i < divisor then lo.at (depth-1) i else hi.at (depth-1) (i-divisor)\n\nprivate def unpack (base : Nat) (fuel : Nat) (word : Nat) : List Nat :=\n  match fuel with\n  | 0 => []\n  | n+1 => if word ≤ 1 then [] else forceNat (word % base) fun d => d :: forceNat (word/base) (unpack base n)\n\n'
s += lookup_table('packedLits', packed)
s += lookup_table('packedHints', hint_words)
s += lookup_table('origIndex', [v-1 for v in var])
s += lookup_table('inputShape', shapes)
s = s.replace('private def origIndex (', 'def origIndex (')
s = s.replace('private def inputShape (', 'def inputShape (')
s += "\ndef clause (i : Nat) : List Nat := unpack 4096 80 (packedLits i)\n"
s += "def hints (i : Nat) : List Nat := unpack 16384 430 (packedHints (i - 3887))\n"
s += "end OMAProof.BalancedCaps982.Data\n"
digest = hashlib.sha256(s.encode()).hexdigest()
assert digest == '2a9b268f61cd18b251ce284efe6e0a77fc67e533fa5ebe6c0a963429f53a1194', digest
args.output.write_text(s)
print("generated", args.output, digest)
