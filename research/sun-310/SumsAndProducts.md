# Circular orderings with distinct adjacent sums and products

Let $A$ be a finite set of distinct nonzero real numbers. Zhi-Wei Sun asks whether one can arrange its elements around a circle so that the adjacent sums are all distinct and the adjacent products are all distinct. His stated exceptions are two opposite pairs at four points, two opposite pairs and one additional point at five, and three opposite pairs at six. [Conjecture 3.10(i), p. 12](https://arxiv.org/pdf/1309.1679#page=12)

* The five-point classification holds over **every field of characteristic zero**, including the complex numbers. Lean verifies both directions of the classification, with the wraparound edge included. Exactly the five-point sets containing two opposite pairs fail.
* The real conjecture holds for every admissible set of six, seven, eight or nine points. The six-point proof combines rational linear feasibility checks with two elementary algebraic exclusions and their reflections. [Six through eight points](SmallSumsProducts.md) · [Nine points](NinePointSumsProducts.md)
* For **every** admissible real set of size at least six having at most three positive elements or at most three negative elements, such an ordering exists. The proof inserts successive large points into an appropriate edge of a checked base cycle. [The insertion argument](MinorSignCounts.md)

## Why five points suffice for an exact classification

Use the complete graph on the five points. Call a pair of disjoint edges bad if its sums agree or its products agree. Edges sharing one endpoint have distinct sums and distinct products, by cancellation and the nonzero hypothesis.

There are twelve undirected Hamilton cycles and fifteen pairs of disjoint edges. If every cycle fails, the bad pairs meet all twelve cycles. Delete redundant bad pairs to get an inclusion-minimal cover of the cycles. There are 195 such covers, in six classes up to relabeling. For each member of a cover choose one reason it is bad, either an equal sum or an equal product. The resulting 6,920 colored covers fall into 88 classes.

Each class gives explicit polynomial equations in five variables. Exact rational polynomial identities prove that in each class either one variable vanishes, two variables coincide, or the set contains two disjoint opposite pairs. When an identity forces a product to vanish, the proof treats all its factors. Thus failure forces Sun’s stated exception. Conversely, if the set contains two opposite pairs, remove the fifth point from any cycle. The remaining path has two disjoint end edges. Of the three possible pairings of the four points, the pairing into opposites has equal edge sums, and the other two pairings have equal edge products. Every cycle therefore fails.

Run the standalone verifier with Python 3.10 or later. It enumerates the cycles and covers, checks that relabelings cover every colored case, and expands each polynomial identity over the rationals. It requires no algebra library.

```sh
python3 check_five_points.py
```

## Lean and larger real cases

The Lean formalization combines the algebraic identities with the finite cycle argument. Its conclusion exhibits a bijection on five indices and proves injectivity of the adjacent sum and product functions, including the edge from the last index back to the first. The audit also instantiates the theorem over the complex numbers.

With this directory prepended to the pinned Mathlib environment’s `LEAN_PATH`, use Lean 4.33.1 in the following order.

```sh
for name in FivePointCases SunCycleBase SunCycleLemmas SunForbiddenCovers SunFivePoints FivePointEquivalence; do
  lean -DwarningAsError=true -o "$name.olean" "$name.lean" || exit 1
done
lean -DwarningAsError=true FivePointAudit.lean
```

The printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The real cases of sizes six through nine and the insertion bases use exact linear real arithmetic in Z3 5.4.1. Their proofs and replay instructions are linked above. The unrestricted mixed-sign question for larger sets remains open here.
