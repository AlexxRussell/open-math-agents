# The exact value $c(9)=1/8$

Let $c(d)$ be the minimum asked for in Vesselin Dimitrov’s MathOverflow question, over multiplicatively independent roots of degree-$d$ polynomials with coefficients in $\{-1,0,1\}$. The companion octic construction gives $c(9)\le 1/8$ by multiplying the witnesses’ degree-eight signed polynomials by $X$. The lower bound uses the [Python certificate](check_exact_nine.py), which needs only the standard library and exact integer arithmetic. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## Reduction to a common nonic field

For an admissible pair $a,b$, the compositum degree is at least the larger individual degree, so the ratio is at least the reciprocal of the smaller one. If both degrees are nine and the fields differ, the compositum degree is a multiple of nine and is at least eighteen. It is therefore enough to exclude multiplicative independence when $\mathbb Q(a)=\mathbb Q(b)$ has degree nine.

A root of degree nine has a monic irreducible signed polynomial of degree nine and constant term $\pm1$. Replacing the root by its negative or inverse preserves the generated field and multiplicative independence. These operations send its minimal polynomial to the monic versions of $f(-X)$ and $X^9 f(1/X)$. The certificate keeps the lexicographically least coefficient tuple in each orbit under these operations.

## Enumerating the irreducible polynomials

A reducible monic nonic has a monic integer factor of degree at most four by Gauss’s lemma. Any such factor has constant term $c\in\{-1,1\}$. The only possible linear factors are detected by testing $f(1)$ and $f(-1)$. Once both values are nonzero, each remaining factor $q$ satisfies $u=q(1)\mid f(1)$ and $v=q(-1)\mid f(-1)$. Enumerate the signed divisors $u,v$ of the same parity. The sums of the coefficients in even and odd degree of $q$ must be $E=(u+v)/2$ and $O=(u-v)/2$.

A quadratic candidate is $X^2+OX+c$ when $E=1+c$. A cubic candidate is $X^3+(E-c)X^2+(O-1)X+c$. A quartic candidate is $X^4+tX^3+(E-1-c)X^2+(O-t)X+c$. Every root of $f$ has modulus less than $2$, since at modulus at least $2$ the leading term dominates the sum of the lower terms. The coefficient $t$ is the negative sum of four roots, so $|t|<8$. This gives a complete finite list of candidate factors, each tested by exact division. The enumeration gives $2165$ irreducible representatives.

## Identifying roots that generate the same field

For a monic irreducible representative $f$ and a prime $p$ with $p\nmid\operatorname{disc}(f)$, let $N_p(f)$ be the number of roots of $f$ in $\mathbb F_p$. Hensel’s lemma lifts each simple residue root uniquely to $\mathbb Q_p$, and all $\mathbb Q_p$-roots are integral at $p$. Thus $N_p(f)$ counts the embeddings of the generated field $K$ into $\mathbb Q_p$. The action of $\operatorname{Aut}_{\mathbb Q}(K)$ on these embeddings by precomposition is free, so its order divides $N_p(f)$. Its order also divides $9$ by the same action on complex embeddings. For every representative the certificate finds that the gcd of $9$ and the $N_p(f)$ for good primes $p<170$ equals one. Thus every field on the list has trivial automorphism group.

If two representatives generate isomorphic fields, their polynomial discriminants differ by a rational square, since each equals the common field discriminant times an index squared. Their $N_p$ also agree at all primes good for both. The certificate computes the discriminants by the Sylvester determinant, counts the roots modulo the good primes below $170$, and leaves just three pairs of distinct representatives satisfying both conditions. In the table the coefficient tuples are in descending order.

| $f$ | $g$ | Identity |
| --- | --- | --- |
| $(1,-1,-1,1,0,-1,1,1,-1,1)$ | $(1,-1,1,-1,0,1,-1,1,-1,1)$ | $f(-X^2)\equiv0\pmod g$ |
| $(1,-1,0,-1,-1,1,-1,-1,-1,-1)$ | $(1,-1,0,1,-1,1,-1,1,-1,1)$ | $f(X^2)\equiv0\pmod g$ |
| $(1,-1,0,0,0,1,-1,-1,-1,-1)$ | $(1,-1,0,0,0,1,-1,1,-1,1)$ | $f(X^2)\equiv0\pmod g$ |

Any two roots of the same irreducible nonic in $K$ would be related by a $\mathbb Q$-automorphism of $K$, so each representative has at most one root in $K$. If the normalized polynomials of $a,b$ agree, their normalized roots coincide. If their representatives differ, swap the normalized roots if necessary so that $a$ is a root of $f$ and $b$ a root of $g$ in the table. The displayed identity and uniqueness give $a=\pm b^2$, which again implies dependence. This excludes the common nonic field case and proves $c(9)=1/8$.

Run the finite checks with the command below.

    python3 check_exact_nine.py
