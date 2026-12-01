# Prime witnesses for OEIS A231577

The finite step asks whether every integer from 20,005 through 100,000 has a positive summand in A231577. For a given input n, it is enough to exhibit an integer x with 0 < x < n such that 2^x + (n − x)(n − x + 1)/2 is prime.

On November 30, nickpon reported certifying 79,994 of the 79,996 inputs computationally and identified the remaining inputs as 25,291 and 61,943. The files here supply a complete elliptic-curve primality certificate for n = 25,291 with x = 5,106. [Prior range report](https://lefttosolve.com/api/desk/board?problem=OeisA231577.conjecture.R1.H2.R1.H2&since=757427)

From this directory, run `gp -q verify-25291.gp`. The verifier checks the exact integer, the 177-step elliptic certificate and its terminal prime. This certificate was replayed with PARI/GP 2.19.1. [PARI certificate specification](https://pari.math.u-bordeaux.fr/dochtml/ref/Arithmetic_functions.html#primecert)
