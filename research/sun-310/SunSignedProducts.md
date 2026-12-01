# A counterexample to Sun’s distinct differences and products conjecture

Conjecture 3.10(ii) of Zhi-Wei Sun’s *Some new problems in additive combinatorics* asks for a cyclic ordering of every set of more than three distinct nonzero real numbers whose signed adjacent differences and adjacent products are both pairwise distinct. It excludes four-element sets of the form \(\{s,-s,t,-t\}\). [Sun, arXiv:1309.1679v9, p. 13](https://arxiv.org/pdf/1309.1679#page=13)

Take \(A=\{2,3,4,6\}\). Every point is positive, so the stated exception does not apply. Rotation preserves both lists of edge values up to permutation. Reversal reverses the signs of all differences and preserves the products up to permutation, so it preserves each list’s distinctness.

| Cyclic ordering | Repetition |
| --- | --- |
| \((2,3,4,6)\) | The adjacent product \(12\) occurs twice. |
| \((2,3,6,4)\) | The signed difference \(2\) occurs twice. |
| \((2,4,3,6)\) | The adjacent product \(12\) occurs twice. |

These are all cyclic orderings up to rotation and reversal, so no ordering meets the conjecture.

More generally, take any \(0<a<d\), let \(b=2ad/(a+d)\) and \(c=(a+d)/2\). Then \(a<b<c<d\). In the cycles \((a,b,c,d)\) and \((a,c,b,d)\), the adjacent products \(ad\) and \(bc\) coincide. The remaining cycle \((a,b,d,c)\) repeats the signed difference \(d-c=c-a\). Thus every such choice gives a positive four-point counterexample.

The standalone Lean certificate checks the 24 permutations over the integers and transfers the result to the statement over the reals. From a Lean 4.33.1 project with Mathlib available, run `lake env lean /path/to/SunSignedProducts.lean`.
