"""Check an irreducible quotient missed by the even-evaluation table."""
from itertools import product

from field_arithmetic import canon, evaluate, multiply

F = (1,-2,0,1,-1,2,-2,0,0,-1,2,0,-2,1)
P = (1,-1,-1,0,-1,0,0,0,-1,-1,-1,1,-1,0,1,-1,-1,1)


def mod2_remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f


def signed_multiples(f, degree):
    if degree == 0:
        if all(abs(c)<=1 for c in f):
            yield f
        return
    for leading in product((-1,0,1), repeat=degree-1):
        cofactor = [1]
        for i,c in enumerate(leading, 1):
            cofactor.append(c-sum(d*f[i-j] for j,d in enumerate(cofactor)))
        for constant in (-1,1):
            candidate = tuple(multiply(f, cofactor+[constant]))
            if all(abs(c)<=1 for c in candidate):
                yield candidate


def check():
    bits = 0
    for c in F:
        bits = 2*bits + c%2
    x = 2
    power = x
    for _ in range(13):
        square = sum(1<<(2*i) for i in range(power.bit_length()) if (power>>i)&1)
        power = mod2_remainder(square,bits)
    assert power == x
    assert evaluate(F,0)%2 and evaluate(F,1)%2
    # Every irreducible factor of X^(2^13) - X has degree dividing 13.
    # The two checks exclude degree-one factors, leaving only degree thirteen.

    assert F == canon(F)
    assert tuple(multiply(F,(1,1,1,1,1))) == P
    assert (evaluate(P,1),evaluate(P,-1)) == (-5,3)
    assert not any(any(signed_multiples(F,i)) for i in range(4))
    assert list(signed_multiples(F,4)) == [P]
    print('The example is irreducible and its only monic signed multiple through degree 17 has odd evaluations.')


if __name__ == '__main__':
    check()
