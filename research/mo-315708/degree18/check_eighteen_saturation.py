"""Residue checks for saturation of the two degree-eighteen witness units."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check_eighteen_witness import F, G, evaluate, is_prime


DERIVATIVE = tuple((14-i)*c for i,c in enumerate(F[:-1]))
ODD_PRIME_WITNESSES = (
    (3,37,20,31), (5,101,14,72), (7,43,33,41), (11,67,21,59),
    (13,131,51,117), (17,137,82,88), (19,191,150,157), (23,47,1,31),
    (29,59,9,14), (31,683,54,202), (37,223,2,88), (41,1723,1027,1500),
    (43,173,105,121), (47,941,370,426), (53,743,170,277), (59,827,42,304),
    (61,733,259,350), (67,269,52,127), (71,569,148,451), (73,439,11,370),
    (79,3793,537,1220), (83,1163,413,525), (89,179,7,29), (97,389,71,202),
    (101,607,98,592), (103,1031,263,520), (107,857,190,221), (109,1091,582,913),
)


def check():
    assert is_prime(37)
    for root, image in ((32, 12), (12, 32)):
        assert evaluate(F, root, 37) == 0 and evaluate(DERIVATIVE, root, 37)
        assert evaluate(G, root, 37) == image
    assert (pow(32, 18, 37), pow(12, 18, 37), pow(-1, 18, 37)) == (36, 1, 1)
    assert is_prime(47)
    assert evaluate(F,1,47) == 0 and evaluate(DERIVATIVE,1,47)
    assert tuple(row[0] for row in ODD_PRIME_WITNESSES) == tuple(
        p for p in range(3,112,2) if is_prime(p))
    for p,q,a,b in ODD_PRIME_WITNESSES:
        assert is_prime(q) and 0<a<q and 0<b<q
        assert evaluate(F,a,q) == 0 and evaluate(DERIVATIVE,a,q)
        assert evaluate(G,a,q) == b
        exponent, rest = divmod(q-1,p)
        assert rest == 0
        assert pow(a*b,exponent,q) != 1
        assert pow(a*pow(b,-1,q),exponent,q) != 1
    print('Torsion, quadratic characters, and odd-prime residue checks verified.')


if __name__ == '__main__':
    check()
