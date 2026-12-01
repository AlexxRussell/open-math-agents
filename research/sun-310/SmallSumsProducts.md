# Sun’s adjacent sums and products conjecture for six to eight real points

Every set of six, seven, or eight distinct nonzero real numbers has a cyclic ordering with distinct adjacent sums and distinct adjacent products, apart from Sun’s stated exception of a six-element set invariant under negation. This proves three cases of Conjecture 3.10(i). [Zhi-Wei Sun, *Some new problems in additive combinatorics*](https://arxiv.org/pdf/1309.1679#page=12)

## Zero or one point of one sign

Reflect the set if necessary so that at most one point is negative. With $n$ points indexed from 0 to $n-1$ in increasing order, take the cycle with the edges $(0,1)$ and $(n-2,n-1)$ and every edge $(i,i+2)$. The step-of-two edges form two paths, and the two remaining edges join their endpoints into a single cycle. Write every edge with its smaller endpoint first and sort the edges lexicographically. Both endpoint coordinates are nondecreasing, with at least one increasing between successive edges. The sums are therefore strictly increasing. The products of the positive-positive edges are also strictly increasing. If a negative vertex occurs, the two edges incident to it have distinct negative products and share no product with a positive-positive edge. This construction works for every $n\ge3$.

## Finite check for the remaining sign counts

Reflect if necessary so that the negative points are in the minority or tied, and scale by a positive constant so the greatest positive point is 1. Write the sorted numbers as $x_0<\cdots<x_{n-1}$. A collision between two cycle edges must use disjoint edges, since adding the same number or multiplying by the same nonzero number is injective. For four sorted points $a<b<c<d$, the sole possible sum collision is $a+d=b+c$. For products, the two edge products must have the same sign. Their equality is then equivalent to equality of the sums of their respective logarithms of absolute values.

The finite check uses separate real variables $x_i$ and $\ell_i$ for the numbers and their logarithms of absolute values. It retains the same ordering and equality relations among the $|x_i|$ and among the $\ell_i$, and allows the $\ell_i$ to vary independently subject to those relations. Any genuine counterexample gives a feasible point of this relaxation by setting $\ell_i=\log|x_i|$. A simultaneous sum and product collision for the same pair of edges is impossible, because a sum and product determine the unordered pair as the two roots of a quadratic. The check therefore excludes such simultaneous collisions.

Up to rotation and reversal there are $(n-1)!/2$ cycles. For each one the checker requires a sum or product collision. With six points and three negative points, it also requires that the input lies outside Sun’s exception and excludes the three collision patterns proved impossible below. All resulting constraints are Boolean combinations of rational linear inequalities and equalities. The exact linear real arithmetic solver returns unsatisfiable in each of the seven cases checked.

| Total points | Negative-point counts checked | Cycles per check |
| --- | --- | --- |
| 6 | 2, 3 | 60 |
| 7 | 2, 3 | 360 |
| 8 | 2, 3, 4 | 2,520 |

## Three excluded collision patterns

In this section write $A<B<C<0<D<E<F$ for the six points.

**Pattern I.** Suppose $A+E=B+D$, $A+F=C+D$, $AD=CF$, and $AE=BF$. The two sums give $D=A+t$, $E=B+t$, and $F=C+t$ for some $t$. Substitution in $AD=CF$ gives $(A-C)(A+C+t)=0$, so $t=-A-C$. Thus $D=-C$ and $F=-A$. The equality $AE=BF=-AB$ gives $E=-B$ because $A\ne0$. The set then consists of three opposite pairs.

**Pattern II.** Suppose $A+E=B+D$, $B+E=C+D$, $A+F=C+D$, $A+D=B+C$, $AB=DF$, and $AC=DE$. The first two equalities show that $B-A=C-B=E-D=h>0$. The third gives $F-E=h$. Set $C=-c$, where $c>0$. The fourth equality gives $D=h-c$, so
$$
(A,B,C,D,E,F)=(-c-2h,-c-h,-c,h-c,2h-c,3h-c).
$$
Substituting in $AB=DF$ gives $h(7c-h)=0$. Substituting in $AC=DE$ gives $h(5c-2h)=0$. These contradict $h,c>0$.

The third pattern is the reflection of Pattern II, obtained by replacing $(A,B,C,D,E,F)$ by $(-F,-E,-D,-C,-B,-A)$. The same reasoning excludes it.

## Adding larger points of one sign

For seven or eight points whose two largest magnitudes belong to numbers of the same sign, strictly above all other magnitudes, a valid cycle can be chosen to contain the edge between those two points. Reflect so both are positive, and keep only cycles containing the edge $(n-2,n-1)$ in the finite check. Add the strict constraint $-x_0<x_{n-2}$ when there are negative points. The remaining cases use the edge construction above, which contains $(n-2,n-1)$.

Suppose a valid cycle contains the edge joining its two largest magnitudes, which after reflection are $0<a<b$. Add a new point $M>b$ and replace the edge $a-b$ by the path $a-M-b$. Each new sum is strictly greater than $a+b$, which bounds every old sum, and each new product is strictly greater than $ab$, which bounds every old product. The two new sums and the two new products are distinct because $a<b$. The cycle remains valid and contains the edge between the new two largest magnitudes, $M$ and $b$. The same insertion works repeatedly.

In particular, for any $n\ge8$, the conjecture holds if the $n-6$ points of greatest magnitude all have the same sign, with all those magnitudes strictly above the other six. Start with the eight smallest magnitudes and use the cycle containing its largest pair. Add the remaining points in order of magnitude by the insertion just proved.

## Replay

With `z3-solver` installed, run `python3 check_six_to_eight.py`. It prints the Z3 version and constructs each formula directly, including the variants that require the largest pair. The nonlinear calculations for the three excluded patterns are given above. The checks were replayed with Z3 5.4.1.
