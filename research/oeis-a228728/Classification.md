# The smallest counterexamples and their classification through ten points

Seven is the least possible number of points in a counterexample to the [endpoint conjecture](https://oeis.org/A228728). Up to translation, nonzero scaling, and the resulting reversal, the following table lists every counterexample with at most ten distinct real points. The last edge returning to the start counts throughout.

| Size | Representatives |
|---|---|
| At most 6 | None |
| 7 | {0,1,2,3,4,5,8} and {0,2,3,4,5,7,9} |
| 8 | {0,1,2,3,4,5,6,9} |
| 9 | {0,1,2,3,4,5,6,7,11} and {0,1,3,4,5,6,7,8,11} |
| 10 | {0,1,2,3,4,5,6,7,8,12} and {0,1,3,4,5,6,7,8,9,12} |

The [short parity proof](A228728.md) gives one seven-point counterexample without a classification. Its [Lean certificate](A228728.lean) verifies the disproof. The larger classification is an exact-arithmetic computational proof over all real point configurations.

## Why finitely many branches cover all real coordinates

Order the points and translate the least to zero. The consecutive gaps form a vector $g$ of strictly positive real numbers. Each distance is a sum of consecutive gaps. Two distances coincide precisely on a linear hyperplane with integer coefficients. Rational row operations therefore describe every equality in the search with no rounding.

On a current subspace $V$, say an equality is forced if its coefficient vector belongs to the span of the equations defining $V$. Suppose an ordering containing the extremal edge has no forced equality. Every counterexample in $V$ must belong to at least one of the subspaces obtained by equating a pair of distinct edge lengths from this ordering. Each new equality lowers the dimension. The search discards subspaces that have no strictly positive gap vector. For efficiency it chooses the ordering with the fewest feasible branches. The choice has no effect on completeness.

If every ordering containing the extremal edge already has a forced collision, examine every unrestricted cyclic ordering. If each also has a forced collision, no point in this branch is a counterexample. If some ordering has no forced collision, then it is valid away from finitely many proper subspaces. In sizes three through ten every surviving positive branch has dimension one. Normalizing its gaps gives a unique primitive integer representative. An exhaustive check at that representative verifies both the unrestricted witness and the impossibility of including the extremal edge. Reflections are identified only at the end. For one point the prescribed endpoints already coincide. For two points the two circular edge lengths are equal.

## Reproduction

Run `python3 classify_endpoints.py` from this directory, or give selected sizes as arguments. It uses exact row reduction and Fourier–Motzkin elimination for strict linear inequalities. It checks the reported configurations directly. It also checks that each surviving branch is a ray, and stops if it encounters a higher-dimensional family.

An independent implementation, `python3 minimum_simplex.py`, reproduces the minimality result and all four oriented exceptional rays at seven points. It normalizes the positive gaps to sum to one, enumerates vertices of the corresponding closed nonnegative polytope by their supports, and checks if the supports collectively cover every coordinate. If they do, averaging the corresponding vertices gives a strictly positive vector. Conversely any strictly positive feasible vector is a convex combination of vertices with that property. Both scripts use only the Python 3 standard library.
