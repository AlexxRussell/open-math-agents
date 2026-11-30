# The exact minimum in degree ten

The field-degree ratio in Vesselin Dimitrov’s question satisfies **$c(10)=1/8$**. The octic pair gives the upper bound after multiplying its signed polynomial by $X^2$. The lower bound follows from the finite check below. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials) · [Octic construction](ExactEight.md)

## Reducing to equal fields of degree nine or ten

For a pair of roots with individual degrees $r,s$, the ratio is at least $1/\min(r,s)$. If $r,s\in\{9,10\}$ differ, the compositum has degree divisible by $90$, so the ratio is one. If $r=s\in\{9,10\}$ and the fields differ, the compositum has degree at least $2r$, so the ratio is at least $2/r>1/8$. It remains to exclude multiplicatively independent roots that generate the same field of degree nine or ten.

A degree-ten generator has a monic signed minimal polynomial with constant term $\pm1$. A degree-nine generator has a monic minimal polynomial that is either signed itself or arises by dividing a monic signed decic with constant term $\pm1$ by $X-1$ or $X+1$. Indeed, the cofactor of a nonic minimal polynomial has degree one and is integral by Gauss’s lemma. If the signed decic has zero constant term, the cofactor is $X$ because the nonic is irreducible. Otherwise the constant terms of both factors are $\pm1$.

Negation and inversion preserve both the generated field and multiplicative independence. They preserve the sets of admissible nonics and decics above. For inversion, apply the reciprocal operation to a signed decic of constant term $\pm1$, or apply it to the signed nonic itself. The certificate keeps the lexicographically least coefficient tuple in each orbit.

## The finite enumeration

Every root of a monic signed polynomial has modulus less than $2$, since at modulus at least $2$ the leading term dominates the lower terms. The same bound holds for every factor in the enumeration. A reducible nonic or decic has a monic integer factor $q$ of degree at most four or five, respectively, with constant term $c\in\{-1,1\}$. Linear factors are detected by evaluating at $1$ and $-1$. Once these evaluations are nonzero, let $u,v$ range over the signed divisors of $f(1),f(-1)$ of the same parity. Setting $E=(u+v)/2$ and $O=(u-v)/2$ gives the possible even- and odd-degree coefficient sums of $q$.

The quadratic, cubic, and quartic candidates follow from these two sums as in the nonic check. A quintic candidate has the form
$$
q(X)=X^5+tX^4+sX^3+(E-t-c)X^2+(O-1-s)X+c.
$$
The bounds $|t|<10$ and $|s|<40$ follow by taking the first and second elementary symmetric functions of the five roots. The additional divisibility condition $q(2)\mid f(2)$ reduces the trials. For the quintic, $q(2)=30+12t+6s+4E+2O-3c$ fixes $s$ once $q(2)$ and $t$ are chosen. The certificate tests divisibility of every candidate using integer polynomial division. [Nonic factor enumeration](ExactNine.md#enumerating-the-irreducible-polynomials)

| Individual degree | Representatives | Irreducible representatives | Distinct pairs remaining after the field invariants |
| ---: | ---: | ---: | ---: |
| 9 | 5,374 | 3,313 | 13 |
| 10 | 10,044 | 6,736 | 3 |

## Comparing generators

As in the degree-nine check, two irreducible polynomials that generate isomorphic fields have discriminants in the same rational square class and equal root counts modulo every prime good for both. Here a prime is good when it does not divide the polynomial discriminant. At such a prime Hensel’s lemma identifies the number of residue roots with the number of embeddings into $\mathbb Q_p$. The order of the automorphism group divides the gcd of all these counts and the degree. The certificate uses primes below $170$. [Field invariants](ExactNine.md#identifying-roots-that-generate-the-same-field)

For each irreducible representative $f$, the sign and reciprocal transformations that fix $f$ give automorphisms of its generated field. Their images of a root $a$ lie in $\{a,-a,a^{-1},-a^{-1}\}$ and are distinct because any coincidence would force $a$ to have degree at most two. The order bound from the gcd equals the number of these transformations, including the identity, except in two decic cases. Thus the listed transformations exhaust the automorphisms in every other case.

- The alternating decic $(X^{11}+1)/(X+1)$ has roots of unity and supplies no admissible generator.
- For $F(X)=X^{10}-X^9+X^8+X^5+X^4+1$, the gcd bound is two. Set $G(X)=(X^9+X^7-X^6+X^5+X^3+X^2-X-1)/2$. The certificate verifies $F(G(X))\equiv0\pmod F$, $G(X)^3\equiv X^3\pmod F$, and $G(X)\not\equiv X\pmod F$. Thus the only nonidentity automorphism sends $a$ to $G(a)$, which has the same cube as $a$.

In all admissible cases, any two roots of the same representative in a common field are therefore multiplicatively dependent. For each of the remaining $13+3$ pairs of distinct representatives $f,g$, the certificate finds a relation of the form $f(\pm X^{\pm2})\equiv0\pmod g$, allowing $f,g$ to be exchanged. If $b$ is a root of $g$ and $a$ is a root of $f$ in $\mathbb Q(b)$, then $a$ and the signed square or inverse square of $b$ both generate the same field and are related by an automorphism. Under that automorphism the image of $b$ is multiplicatively dependent with $b$ by the automorphism classification above. Applying it to the signed square or inverse square yields a multiplicative relation between $a$ and $b$. This excludes every common-field case of degree nine or ten and proves the lower bound.

Run the certificate from the directory containing both Python files.

    python3 check_exact_ten.py

[Degree-ten certificate](check_exact_ten.py) · [Shared arithmetic routines](check_exact_nine.py)
