# The exact minimum in degree fourteen

The minimum in Vesselin Dimitrov’s question is **$c(14)=1/12$**. Multiplying the signed degree-thirteen witness by $X$ gives the upper bound. If the smaller individual field degree is at most twelve, the ratio is at least $1/12$. Different degrees thirteen and fourteen give ratio one, since the degrees are coprime. Equal degrees $r\in\{13,14\}$ with different fields give a ratio at least $2/r>1/12$. It suffices to exclude independent pairs that generate a common field of degree thirteen or fourteen. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials) · [Degree-thirteen witness](ExactThirteen.md)

## Enumerating the minimal polynomials

A degree-fourteen minimal polynomial is a monic signed polynomial with constant term $\pm1$. A degree-thirteen minimal polynomial is either monic and signed or comes from dividing a monic signed degree-fourteen polynomial by $X-1$ or $X+1$. This follows by Gauss’s lemma, removing a factor of $X$ if the source has zero constant term. Negating or inverting a root preserves the generated field, multiplicative independence, and the list of allowable minimal polynomials. The certificate retains one representative per orbit.

The factor tests through degree six are as in degree twelve. A reducible degree-fourteen polynomial may require a factor of degree seven. It suffices to test factors of the form
$$
q(X)=X^7+tX^6+sX^5+wX^4+zX^3+(E-t-w-c)X^2+(O-1-s-z)X+c ,
$$
where $c=\pm1$ and $E,O$ are the sums of the even- and odd-degree coefficients. Find $E,O$ from the signed divisors $q(1),q(-1)$ of the two corresponding values of the polynomial being factored, as for sextic factors. Set $A=5t+w$ and $B=5s+z$. Evaluating at $\pm2$ and $\pm3$ gives
$$
\begin{aligned}
q(2)+q(-2)&=24A+8E-6c,\\
q(2)-q(-2)&=252+12B+4O,\\
q(3)+q(-3)&=720t+144A+18E-16c,\\
q(3)-q(-3)&=4368+240s+48B+6O.
\end{aligned}
$$
The signed divisors at $2,-2$ determine $A,B$, and those at $3,-3$ determine $t,s$, hence $w,z$. Every root of $q$ has modulus less than two because it is a root of the signed source. The elementary symmetric sums give $|t|<14$, $|s|<84$, $|w|<280$, and $|z|<560$. Test each candidate by exact integer polynomial division. The possible divisor degrees modulo $2$ can eliminate a degree-seven factor before these tests. [Earlier factor tests](ExactTwelve.md#exact-factor-enumeration)

| Field degree | Candidate representatives | Irreducible representatives | Distinct pairs surviving the field invariants |
| ---: | ---: | ---: | ---: |
| 13 | 434,756 | 299,099 | 30 |
| 14 | 798,984 | 578,504 | 8 |

## Comparing generators

A degree-thirteen field on the list has trivial automorphism group. Its order divides thirteen, and a nontrivial group would make the field Galois. Since the field has a real embedding, all the roots of its minimal polynomial would then be real. If that polynomial is signed, this contradicts the sum-of-squares argument in degree thirteen. If it is a quotient by $X\pm1$, the signed degree-fourteen source would have all roots real, and the same argument applies to the source. [Degree-thirteen automorphism argument](ExactThirteen.md#excluding-a-common-degree-thirteen-field)

For degree fourteen, the automorphism group order divides the gcd of the degree and the root counts modulo good primes. The certificate uses primes below $170$ and finds that the bound equals the number of sign and reciprocal symmetries except for
$$
f(X)=X^{14}-X^9+X^7+X^4+X^2+1 .
$$
Here the bound is two. The certificate checks that the nontrivial image of a root is given by
$$
g(X)=\frac{-X^{13}+X^{12}+X^{11}-X^{10}-X^9+2X^8-X^6+X^5+X^4-2X^3-X+1}{2}.
$$
It verifies $f(g(X))\equiv0$ and $g(X)^3\equiv\pm X^3$ modulo $f$. Thus every automorphism in either degree sends a generator to a multiplicatively dependent root.

The discriminant square classes and good-prime root counts exclude all but the distinct pairs in the table. For each survivor the certificate verifies $f(\pm X^{\pm2})\equiv0\pmod g$ in one direction. Thus a root of one polynomial in the common field is a signed square or inverse square of a root of the other. All other roots in the common field come from its automorphisms and are still multiplicatively dependent. This excludes all remaining cases and proves $c(14)=1/12$.

Run the standard-library verification from the directory containing the earlier certificates.

    python3 check_exact_fourteen.py

The same checks can run in three processes with resumable batches. Start with a fresh batch directory, or reuse the directory from a previous run to continue it.

    python3 check_fourteen_resumable.py ./fourteen-batches --workers 3

[Degree-fourteen certificate](check_exact_fourteen.py) · [Resumable runner](check_fourteen_resumable.py)
