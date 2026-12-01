# Sun’s adjacent sums and products conjecture for nine real points

Every set of nine distinct nonzero real numbers has a cyclic ordering whose adjacent sums are pairwise distinct and whose adjacent products are pairwise distinct. This is the nine-point case of Conjecture 3.10(i). [Zhi-Wei Sun, *Some new problems in additive combinatorics*](https://arxiv.org/pdf/1309.1679#page=12)

## At most one point of one sign

Reflect if necessary so that at most one point is negative. Index the points from 0 to 8 in increasing order. Use the cycle with the edges $(0,1)$ and $(7,8)$ and each $(i,i+2)$ for $0\leq i\leq6$. The step-of-two edges make two paths, and the remaining edges join the paths into a cycle. Listing the edges lexicographically with their endpoints ordered increasingly makes both endpoint coordinates nondecreasing. Their sums are distinct, as are the products of the edges between positive vertices. If there is a negative vertex, its two incident products are negative and distinct because the other endpoints are distinct.

## Two, three, or four negative points

Reflect if necessary so that there are at most four negative points, and scale positively so the largest point is 1. The verifier assigns ordered real variables $x_0<\cdots<x_8$ with the indicated signs and separate real variables $\ell_i$ standing for $\log|x_i|$. It requires that the $\ell_i$ have the same ordering and equalities as the $|x_i|$. Every actual set supplies such an assignment.

A collision must occur on disjoint edges because the points are distinct and nonzero. A sum collision between two edges is a linear equality in the $x_i$. A product collision is possible only if the two edge products have the same sign, in which case the sums of the corresponding $\ell_i$ agree. For each pair of disjoint edges with products of the same sign, the verifier also forbids both equalities holding together. Indeed, a sum and product determine the unordered pair as the roots of a quadratic. These constraints are all necessary for an actual set.

For each specified cycle the verifier requires at least one collision. It is sufficient to use the specified cycles alone. If a set has no valid cycle, then in particular each specified cycle has a collision. The verifier uses a fixed list of 21 cycles for two negative points, 107 for three, and 175 for four. The resulting formulas are unsatisfiable in all three cases. This completes the proof.

## Replay

Keep `check_nine_points.py` and `nine_templates.json` in the same directory. With `z3-solver` installed, run `python3 check_nine_points.py`. The script checks that every template is a permutation and constructs the exact rational linear arithmetic clauses from the template edges. The proof uses these fixed templates and does not depend on how they were found. The checks were replayed with Z3 5.4.1.
