# Sun’s conjecture with two or three negative points

The cyclic ordering required by Conjecture 3.10(i) exists for every set of at least nine points with two negative points and for every set of at least ten points with three negative points. The same applies after reversing the signs. These conclusions allow the magnitudes of the negative points to be arbitrary. [Zhi-Wei Sun, *Some new problems in additive combinatorics*](https://arxiv.org/pdf/1309.1679#page=12)

## Inserting a larger positive point

Suppose a valid cycle has no edge between two negative points and its largest positive point $b$ is adjacent to the second- or third-largest positive point. Let $a$ be the largest positive neighbor of $b$. Then $a+b$ bounds every old sum and $ab$ bounds every old product. For edges incident to $b$ this follows from the choice of $a$. Every other positive-positive edge has its smaller endpoint at most $a$, since $a$ is at worst the third-largest positive point. Its larger endpoint is less than $b$. Mixed edges have negative products and sums less than $b$.

Add any new positive number $M>b$, replacing the edge $a-b$ by $a-M-b$. The two new sums are distinct and exceed $a+b$. The two new products are distinct and exceed $ab$. The new cycle still has no edge between two negative points, and its maximum $M$ is adjacent to its second-largest positive point $b$. The argument can be repeated to add any number of larger positive points.

## Exact finite bases

For nine points with two negatives and ten points with three negatives, the verifier tests fixed families of cycles with the insertion property. It checks the cycles contain no negative-negative edge and that the largest positive point is adjacent to one of the next two. For each family appropriate to the number of negative points it then assumes every cycle has a sum or product collision. The same exact linear relaxation used in the nine-point proof makes both systems unsatisfiable. Thus an insertable valid cycle exists for each base case.

For a larger set, take all of its negative points and the smallest positive points needed to obtain the corresponding base size. Use the base cycle and insert the remaining positives in order. The only assumption on magnitude in an insertion is that the new point exceeds the previous positive maximum.

## Replay

Keep `check_nine_points.py`, `check_minor_sign_counts.py`, and `minor_sign_templates.json` in the same directory. With `z3-solver` installed, run `python3 check_minor_sign_counts.py`. The checks were replayed with Z3 5.4.1.
