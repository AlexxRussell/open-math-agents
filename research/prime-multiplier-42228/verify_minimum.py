"""Verify the exact A179289/A187467 value at exponent 42228.

The default uses GMP's general modular exponentiation. Use --stdlib to perform
the same checks with Python's built-in pow. The certificate needs no network.
"""
import argparse
import ctypes as C
import gzip
from ctypes.util import find_library
from hashlib import sha256
from math import isqrt
from multiprocessing import Pool
from pathlib import Path
from time import monotonic

E=42228
P=553649

def primes_to(n):
    flags=bytearray([1])*(n+1)
    flags[:2]=bytes(2)
    for x in range(2,isqrt(n)+1):
        if flags[x]:
            flags[x*x::x]=bytes((n-x*x)//x+1)
    return [x for x,f in enumerate(flags) if f]

class Mpz(C.Structure):
    _fields_=[('alloc',C.c_int),('size',C.c_int),('limbs',C.c_void_p)]

class GMP:
    def __init__(self):
        library = find_library('gmp')
        if not library:
            raise RuntimeError('GMP was not found. Install GMP or pass --stdlib.')
        lib=C.CDLL(library)
        p=C.POINTER(Mpz)
        def function(name,args,res=None):
            f=getattr(lib,'__gmpz_'+name)
            f.argtypes=args
            f.restype=res
            return f
        self.init=function('init',[p])
        self.clear=function('clear',[p])
        self.set_ui=function('set_ui',[p,C.c_ulong])
        self.mul_2exp=function('mul_2exp',[p,p,C.c_ulong])
        self.sub_ui=function('sub_ui',[p,p,C.c_ulong])
        self.powm=function('powm',[p,p,p,p])
        self.cmp_ui=function('cmp_ui',[p,C.c_ulong],C.c_int)

    def passes(self,p,a):
        n,e,b,r=[Mpz() for _ in range(4)]
        for z in (n,e,b,r):self.init(z)
        self.set_ui(e,p);self.mul_2exp(e,e,E)
        self.sub_ui(n,e,1);self.set_ui(b,a)
        self.powm(r,b,e,n)
        same=self.cmp_ui(r,a*a)==0
        for z in (n,e,b,r):self.clear(z)
        return same

backend=None

def init(use_gmp):
    global backend
    if use_gmp:backend=GMP()

def verify_fermat(row):
    p,a=row
    nplus=p<<E
    if backend is None:
        same=pow(a,nplus,nplus-1)==a*a
    else:
        same=backend.passes(p,a)
    if same:
        raise ValueError(f'Fermat witness failed at multiplier {p}')
    return p

def verify_table(path,use_gmp,workers,shard,shards):
    data=path.read_bytes()
    if path.suffix==".gz":data=gzip.decompress(data)
    lines=data.decode("ascii").splitlines()
    primes=primes_to(P)
    if len(primes)!=45601 or primes[-1]!=P or len(lines)!=45600:
        raise ValueError("Wrong multiplier count or upper witness index")
    todo=[]
    factor_count=0
    for expected,(p,line) in enumerate(zip(primes,lines),1):
        index,multiplier,kind,w=line.split();a=int(w)
        if int(index)!=expected or int(multiplier)!=p:
            raise ValueError(f'Missing or incorrect prime multiplier at row {expected}')
        if kind=='factor':
            if not (2<=a and a.bit_length()<E and p*pow(2,E,a)%a==1):
                raise ValueError(f'Invalid proper divisor at row {expected}')
            factor_count+=1
        elif kind=='fermat' and a == 2:
            todo.append((p,a))
        else:raise ValueError(f'Invalid witness type or size at row {expected}')
    subset=todo[shard::shards]
    start=monotonic()
    with Pool(workers,initializer=init,initargs=(use_gmp,)) as pool:
        for i,_ in enumerate(pool.imap_unordered(verify_fermat,subset),1):
            if i%100==0:print(f'Fermat {i}/{len(subset)}',flush=True)
    print(f'{factor_count} proper divisors, {len(subset)}/{len(todo)} Fermat witnesses, shard {shard+1}/{shards}, elapsed {monotonic()-start:.1f}s',flush=True)
    print('table SHA-256',sha256(data).hexdigest())

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('table',type=Path)
    ap.add_argument('--stdlib',action='store_true')
    ap.add_argument('--workers',type=int,default=2)
    ap.add_argument('--shard',type=int,default=0)
    ap.add_argument('--shards',type=int,default=1)
    args=ap.parse_args()
    if not (0<=args.shard<args.shards and args.workers>0):raise SystemExit('Invalid shard or worker count')
    verify_table(args.table,not args.stdlib,args.workers,args.shard,args.shards)
