# Two signed roots generating the same degree-twelve field

For every $d\geq17$, the degree-ratio minimum in Dimitrov’s question is at most $1/12$. [Original MathOverflow question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Let $a$ be any root of $F=X^{12}-X^9+X^7-X^4-X^3+X+1$ and let $b=G(a)/11$, where

$$
G=-2X^{11}+3X^{10}+X^9+6X^8-9X^7+6X^6+2X^5+8X^4+X^3-5X^2+2X-5.
$$

These units were found by screening this degree-twelve field. [LMFDB field 12.0.66699927001.1](https://www.lmfdb.org/NumberField/12.0.66699927001.1)

Set

$$
H=X^{12}+2X^{10}+2X^9+3X^8+5X^7+5X^6+7X^5+6X^4+5X^3+4X^2+2X+1.
$$

Both $F$ and $H$ are irreducible modulo 13. The certificate checks that each reduction divides $X^{13^{12}}-X$ and is coprime to $X^{13^6}-X$ and $X^{13^4}-X$. It verifies $H(G(X)/11)\equiv0\pmod F$ by clearing denominators. Thus $\mathbb Q(a)=\mathbb Q(b)$ has degree twelve. The generator $a$ is a signed root directly, and $b$ is a root of

$$
P=X^{17}-X^{16}+X^{15}+X^{14}+X^{12}+X^{11}-X^8+X^6-X^5-X^2-X-1,
$$

because $P=(X^5-X^4-X^3+X^2+X-1)H$.

## Independence by reduction

The ring $\mathbb Z[a,1/11]$ contains $a,b$ and their inverses, since they satisfy monic polynomials with constant term 1. The following substitutions define maps from this ring into the displayed finite fields.

| Prime | Image of $a$ | Image of $b$ | Quadratic characters of $(a,b)$ |
|---:|---:|---:|:---:|
| 73 | 5 | 47 | $(-1,-1)$ |
| 73 | 53 | 35 | $(-1,+1)$ |
| 43 | 5 | 26 | |

Since $-1$ is a square modulo 73, applying the first two maps to $a^k b^\ell=\pm1$ forces both exponents to be even. The square of the product with halved exponents is the original sign. The sign cannot be $-1$, since the third map would give a square root of $-1$ in $\mathbb F_{43}$. The product with halved exponents is therefore again $\pm1$, and repeating forces $k=\ell=0$.

Padding $F,P$ gives signed polynomials of every common degree at least 17. The three field degrees are all twelve, so the ratio for the pair is $1/12$. [Standard-library arithmetic verifier](check_degree_twelve_pair.py)

## Lifting to arbitrary radical exponents

The [PARI/GP check](check_degree_twelve_units.gp) certifies the unit group without GRH and gives free coordinates $(1,0,0,0,0)$ and $(1,-1,0,0,0)$ for $a,b$. These coordinates give independent classes in $K^\times/(K^\times)^p$ for every prime $p$, where $K=\mathbb Q(a)$, since a field element with unit $p$-th power is itself a unit. The roots 5 and 53 of $F$ modulo 73 are simple. By Hensel’s lemma the two evaluations lift to embeddings into $\mathbb Q_{73}$. The character table then rules out squares in $K$ among $\pm a,\pm b,\pm ab$, since a $73$-adic unit that is a square must reduce to a square.

For any positive integers $m,n$ and roots $A^m=a, B^n=b$, Szechtman’s Theorem C applies with $D=F=K$ in its notation. The prime-power conditions hold and the negated-square obstruction is absent. Thus $[K(A,B):K]=mn$. The individual degrees over $\mathbb Q$ are $12m,12n$ and the joint degree is $12mn$. The polynomials $F(X^m),P(X^n)$ remain signed, and raising a multiplicative relation between $A,B$ to the $mn$-th power gives one between $a,b$. Hence the lifted pair also has ratio $1/12$. [Szechtman, Theorem C](https://arxiv.org/pdf/2006.07951)
