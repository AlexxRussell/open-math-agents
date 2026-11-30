# An explicit upper bound for MathOverflow 315708

For every degree \(d\geq 6\), the minimum \(c(d)\) in Vesselin Dimitrov’s question is at most \(1/4\). [Original MathOverflow question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Put \(\varphi=(1+\sqrt5)/2\), and let \(\alpha>1\) and \(-1<\beta<0\) be the two roots of \(X^2-X-\varphi\). Then \(\beta=1-\alpha\), so \(\mathbb Q(\alpha)=\mathbb Q(\beta)=\mathbb Q(\alpha,\beta)\). Both roots satisfy

\[
F(X)=(X^2-X)^2-(X^2-X)-1=X^4-2X^3+X-1.
\]

Modulo 2 this is \(X^4-X-1\). Every irreducible polynomial over \(\mathbb F_2\) of degree 1 or 2 divides \(X^4-X\). The difference between \(X^4-X\) and the reduction of \(F\) is 1, so \(F\) is irreducible modulo 2 and hence over \(\mathbb Q\). The three field degrees are therefore 4.

The embedding sending \(\alpha\) to \(\beta\) also sends \(\beta=1-\alpha\) to \(\alpha\). Thus if \(\alpha^k=\beta^\ell\) for integers \(k,\ell\), then \(\beta^k=\alpha^\ell\), and multiplying gives \((\alpha\beta)^k=(\alpha\beta)^\ell\). Since \(\alpha\beta=-\varphi\) has absolute value greater than 1, this forces \(k=\ell\). The original relation then gives \((\alpha/\beta)^k=1\), and \(|\alpha/\beta|>1\) forces \(k=\ell=0\).

Finally,

\[
(X^2+X+1)F(X)=X^6-X^5-X^4-X^3-1.
\]

Multiplying this polynomial by \(X^{d-6}\) preserves the allowed coefficients and both roots. Their degree ratio is \(4/(4\cdot4)=1/4\). The accompanying Lean theorem certifies the two roots, their multiplicative independence, all three degrees, and the padded polynomial for every \(d\geq6\).
