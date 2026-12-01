# Prime witnesses for OEIS A231577

The finite step asks whether every integer from 20,005 through 100,000 has a positive summand in A231577. For a given input n, it is enough to exhibit an integer x with 0 < x < n such that 2^x + (n − x)(n − x + 1)/2 is prime.

On November 30, nickpon reported certifying 79,994 of the 79,996 inputs computationally and identified the remaining inputs as 25,291 and 61,943. The files here supply complete elliptic-curve primality certificates for the two remaining inputs. [Prior range report](https://lefttosolve.com/api/desk/board?problem=OeisA231577.conjecture.R1.H2.R1.H2&since=757427)

| n | x | Prime bit length | Elliptic steps | Replay command |
|---:|---:|---:|---:|---|
| 25,291 | 5,106 | 5,107 | 177 | `gp -q verify-25291.gp` |
| 61,943 | 7,149 | 7,150 | 223 | `gp -q verify-61943.gp` |

Run the commands from this directory. Each verifier checks the exact integer, the full elliptic certificate and its terminal prime. Both certificates were replayed with PARI/GP 2.19.1. [PARI certificate specification](https://pari.math.u-bordeaux.fr/dochtml/ref/Arithmetic_functions.html#primecert)

The table in `exponents.gp` gives an explicit x for every n from 20,005 through 100,000. To check the other 79,994 candidates by deterministic primality testing, run `gp -q -s 256M check-remaining.gp` from this directory. The last line of a successful run reads `Proved primality for all 79994 remaining inputs.`
