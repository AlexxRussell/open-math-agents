# Factor counts and multiplicities through dimension 1024

For every $2\le n\le1024$, the characteristic polynomial of the symmetrized inclusion matrix of the Boolean algebra on $n$ elements has exactly $n+1$ distinct irreducible factors over $\mathbb Q$. In every dimension the inequality $d(n)\ge n+1$ holds. The general upper bound remains open. Marczinzik originally reported the count through dimension 14. The Left to Solve contributor dtcrb subsequently reported verifying it through dimension 125. [Original question](https://mathoverflow.net/questions/369515) · [Earlier computation](https://lefttosolve.com/api/desk/board?problem=mo-369515) · [All-dimension lower bound](FactorCountLowerBound.md)

## What the finite certificates prove

On homogeneous degree-$k$ binary forms take $\Phi f(x,y)=f(x+y,y)+f(x,x+y)$. Reversal $Jf(x,y)=f(y,x)$ commutes with $\Phi$. The two rational subspaces with $J=\epsilon$, for $\epsilon=\pm1$, have basis
$$
e_j+\epsilon e_{k-j}\quad(0\le j<k/2),\qquad e_j=x^{k-j}y^j.
$$
For even $k$, include the middle monomial $e_{k/2}$ once in the positive sector. With $b(i,j)=\binom ji+\binom{k-j}{k-i}$, the column for a pair has entries $b(i,j)+\epsilon b(i,k-j)$ and the middle column has entries $b(i,k/2)$.

First remove the following monic polynomial $E_{k,\epsilon}$ from each sector characteristic polynomial. The eigenspace formulas giving this divisibility are proved in the companion paper. In odd degree $k=2m-1$,
$$
E_{k,\epsilon}(x)=x^{\lfloor(m+1)/3\rfloor}(x-1)^{[\epsilon=-1]}.
$$
In positive even degree $k=2m$, write $d=m+[\epsilon=1]$, $r=\lfloor m/3\rfloor+[\epsilon=1]$ and $h=\lfloor m/2\rfloor+[\epsilon=1]$. Then
$$
E_{k,\epsilon}(x)=(x-1)^{d-r-h}(x+1)^{h-r}.
$$
Here $d$ is the sector dimension, $r$ is the rank of the order-three averaging projection, and $h$ is the positive rank of the signed swap. On antisymmetric monomial pairs the signed swap has eigenvalue $-(-1)^j$, accounting for its rank there. The rank of the averaging projection follows by pairing its complementary eigenmonomials. Its unique middle eigenmonomial belongs to the symmetric sector. [Eigenspace and multiplicity proofs](BooleanZetaSpectrum.md)

Let $P_{k,\epsilon}(x)$ be the resulting quotient. The integer matrix and the monic divisor give $P_{k,\epsilon}\in\mathbb Z[x]$. For every $5\le k\le1024$, both quotients have positive degree and the certificates establish their irreducibility over $\mathbb Q$.

For a prime $p$, factor $P_{k,\epsilon}$ over $\mathbb F_p$, listing the degrees of the irreducible factors with repetitions. The possible degrees of divisors are the subset sums of that list. Any monic factor over $\mathbb Q$ is integral by Gauss's lemma, and retains its degree modulo every prime. Intersect the sets of subset sums over the primes listed for that sector. The intersection is exactly $\{0,\deg P_{k,\epsilon}\}$. This proves irreducibility even when each individual modular factorization is reducible. Degree one needs no primes.

The two reduced sector polynomials therefore contribute at most two new factors at each step $n-2\mapsto n$ for $n\ge16$. Indeed, the symmetric-power decomposition adds only the degree-$n$ block to the list of block types already present in dimension $n-2$. The roots of $E_{n,\epsilon}$ already occur in these smaller dimensions. The spectral lower bound supplies at least two new factors at each step. Together with the exact initial factorizations through $n=15$, this proves the stated count.

## Multiplicities in Marczinzik's question

In the certified range, each residual polynomial born in degree $k\ge5$ and absent in earlier degrees of the same parity occurs in every later dimension $n\equiv k\bmod2$ with multiplicity
$$
\binom{n}{(n-k)/2}-\binom{n}{(n-k)/2-1}.
$$
Use zero for a binomial coefficient with negative lower index. This is the multiplicity of the degree-$k$ symmetric power in the tensor decomposition. The degree-$k$ sector polynomial occurs once there. All later nontrivial residuals are fresh, and the removed elementary factors are recorded above. The small blocks through degree $15$ are also checked by exact rational factorization.

In particular, for $n=2h+1\le1023$, eigenvalue $3$ has multiplicity $\mathrm{Cat}_{h+1}$. It occurs exactly in the degree-one block. For $n=2h\le1024$, the factor $x^2-5x+2$ has multiplicity $\binom{2h}{h-1}-\binom{2h}{h-2}$, and $x^2-11x+2$ has multiplicity $\binom{2h}{h-2}-\binom{2h}{h-3}$ for $h\ge2$. They first occur in degrees two and four. This gives the two quadratic-factor sequences asked about in the original discussion throughout the certified range. The even Catalan formula for the eigenvalue $2$ already holds for all $h\ge1$. [All-degree even multiplicities](BooleanZetaSpectrum.md)

The complete rational spectrum for odd $5\le n\le1023$ is $\{-3,0,1,3,7\}$. The roots $3,7,-3$ first occur in degrees $1,3,5$, respectively. The elementary factors account for $0,1$, and all residuals in higher odd degrees have degree at least two.

## Reproducing the computation

Run PARI/GP from this directory with the verification script and the prime table in the same directory. The script constructs the integer sector matrices, computes their characteristic polynomials independently modulo each listed prime, checks exact division by the prescribed monic factors, and reconstructs all possible rational factor degrees. It also cross-checks the small sector decomposition and exact quotients over the rationals. [Verification script](verify_factor_certificates.gp) · [Prime witnesses](factor_certificates.txt) · [Direct small-dimensional check](check_factor_lower.gp)
