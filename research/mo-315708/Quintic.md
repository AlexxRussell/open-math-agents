# Explicit upper bounds for the Littlewood field-degree problem

For every $d\geq 7$, the minimum $c(d)$ in Vesselin Dimitrov’s question satisfies $c(d)\leq 1/5$. The proof below exhibits two multiplicatively independent roots of signed polynomials of degree $d$ that generate the same quintic field. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## A quintic witness

Set
$$
f(X)=X^5-X^3-X^2+X+1,\qquad g(X)=X^4-X^3-X^2+1.
$$
Take a real root $\alpha$ of $f$ and put $\beta=g(\alpha)$. Such a root exists since $f(-1)=-1$ and $f(0)=1$. Polynomial division gives $h(g(X))\equiv 0\pmod {f(X)}$ for
$$
h(X)=X^5+2X^4+X^3-2X^2-2X-1.
$$
Both $f$ and $h$ are irreducible over $\mathbb Q$. Their reductions modulo 2 take value 1 at 0 and 1. Their remainders modulo the unique monic irreducible quadratic $X^2+X+1$ are $X$ and $X+1$, respectively. A reducible quintic over a field has an irreducible factor of degree at most two. Thus $[\mathbb Q(\alpha):\mathbb Q]=[\mathbb Q(\beta):\mathbb Q]=5$, and the inclusion $\beta\in\mathbb Q(\alpha)$ gives equality of the two fields.

The same quintic field and units are tabulated in LMFDB. In its notation the listed units are $-1/\alpha$ and $\beta$. The argument below gives an independent finite-field certificate and the degree-seven polynomial needed for this application. [LMFDB field 5.1.1609.1](https://www.lmfdb.org/NumberField/5.1.1609.1)

### Multiplicative independence

The constant terms of the two monic minimal polynomials are units. Hence both $\alpha$ and $\beta$ are units in $\mathbb Z[\alpha]$. There are two homomorphisms from this ring to $\mathbb F_{13}$, obtained by sending $\alpha$ to 4 or 8, since $f(4)\equiv f(8)\equiv 0\pmod {13}$. The images of $(\alpha,\beta)$ are $(4,8)$ and $(8,11)$. In $\mathbb F_{13}$, 4 and $-1$ are squares, while 8 and 11 are nonsquares.

Suppose $\alpha^k\beta^\ell=\pm1$ with $k,\ell\in\mathbb Z$. Applying quadratic characters to the first homomorphism makes $\ell$ even. The second then makes $k$ even. The square of $\alpha^{k/2}\beta^{\ell/2}$ is $\pm1$. This number is real, so its square is $1$ and it is itself $\pm1$. Repeating the argument shows that both $k$ and $\ell$ are divisible by every power of two. Thus $k=\ell=0$.

### Equal polynomial degrees

The polynomial $f$ already has coefficients in $\{-1,0,1\}$. For $\beta$, the identity
$$
(X^2-X+1)h(X)=X^7+X^6-X^4+X^3-X^2-X-1
$$
provides a signed polynomial of degree 7. For any $d\geq7$, multiply $f$ by $X^{d-5}$ and the degree-seven polynomial by $X^{d-7}$. These polynomials put both roots in $\mathcal R_d$ and give the exact ratio $5/(5\cdot5)=1/5$.

[The checked Lean theorem](LittlewoodBoundFive.lean) certifies both signed polynomials, multiplicative independence and all three degrees for every $d\geq 7$. [The exact arithmetic certificate](check_quintic.py) verifies the compositions, factor tests, finite-field reductions, and quadratic characters with Python’s standard library.

## The bound at degree six

A separate quartic construction gives $c(d)\leq 1/4$ for every $d\geq6$. Its [proof](Quartic.md) and [Lean certificate](LittlewoodBound.lean) include the field degrees, multiplicative independence and signed polynomial for every such $d$.

The existence of a positive lower bound uniform in $d$ remains open in this work.
