# An independent pair in a nonic field

For every \(d\geq17\), two multiplicatively independent signed roots generate the same degree-nine field. Their degree ratio is \(1/9\). [Original MathOverflow question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Let \(a\) be a real root of

\[
F=X^9-2X^8+2X^7-X^6+X^5-2X^4+3X^3-X^2-X+1,
\]

and define \(b=G(a)\) with \(G=X^8-X^7-X^3+X^2+X-1\). The search started with unit data in this field. [LMFDB field 9.1.41832233.1](https://www.lmfdb.org/NumberField/9.1.41832233.1)

The polynomial

\[
H=X^9-2X^8+X^7+2X^6-X^5-2X^4+2X^3+X^2-2X+1
\]

satisfies \(H(G(X))\equiv0\pmod F\). Both \(F\) and \(H\) are irreducible modulo 2, as can be checked by rejecting every monic divisor of degree at most four. Hence \(\mathbb Q(b)=\mathbb Q(a)\) and both degrees are nine. The constant terms of \(F,H\) are 1, so \(a,b\) are units in \(\mathbb Z[a]\).

The signed multiples of \(F,H\) are respectively

\[
\begin{aligned}
P&=X^{17}-X^{16}+X^{15}-X^{12}+X^{11}+X^{10}-X^9+X^8-X^7-X^5-X^4+X^2-X-1,\\
Q&=X^{15}-X^{14}+X^{12}+X^{11}-X^9-X^7+X^6-X^3+X-1.
\end{aligned}
\]

Reduction of \(\mathbb Z[a]\) at \(a\mapsto4\) modulo 17 sends \(b\) to 11, giving quadratic characters \((+1,-1)\). At \(a\mapsto5\) modulo 37 it sends \(b\) to 13, giving characters \((-1,-1)\). Since \(-1\) is a square modulo both primes, any relation \(a^k b^\ell=\pm1\) forces first \(\ell\), then \(k\), to be even. Squaring the expression with halved exponents gives the original sign. Because the field is real, that sign must be 1, and the halved expression is again \(\pm1\). Repeating shows \(k=\ell=0\).

Multiplying \(P\) and \(Q\) by the appropriate powers of \(X\) gives polynomials of any common degree at least 17 with the same two roots. The [exact arithmetic verifier](check_nonic_pair.py) checks the polynomial identities and residue calculations using the standard library.
