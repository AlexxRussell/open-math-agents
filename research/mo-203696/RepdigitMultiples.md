# Least restricted-digit multiples of repdigits

Let \(b\ge2,\ k\ge1\), let \(c\) be a positive divisor of \(b-1\), and set
\[
R_j=1+b+\cdots+b^{j-1},\qquad N=cR_k .
\]
Write \(M=\sum_{i\in S}b^i\) for a nonempty finite set \(S\) of nonnegative exponents, and call \(w=|S|\) its weight. Then the **least such multiple of \(N\) is \(R_{kc}\)**. In fact:

1. A multiple has weight \(kc\) precisely when each residue class of exponents modulo \(k\) contains exactly \(c\) members of \(S\).
2. The weights of all positive multiples form the set
   \[
   \{kc+u\,kc+v(b-1):u,v\ge0\}.
   \]
3. Put \(h=\min(kc,b-1)\). Among all positive words with at most \(L<kc+h\) digits, the exact number of multiples is
   \[
   \prod_{j=0}^{k-1}\binom{\lfloor(L+k-1-j)/k\rfloor}{c}.
   \]
   Use \(\binom ac=0\) when \(a<c\). The same product counts the words of weight \(kc\) for every \(L\ge0\).

For example, when \(b=5,\ k=2,\ c=2\), the modulus is \(12\), its smallest restricted-digit multiple is \(1111_5=156\), and every weight-four solution has two ones in even positions and two in odd positions. There are nine multiples of at most six base-five digits. The next possible weight is eight.

## Cyclic rotations

Put \(B=b^k\), \(d=(b-1)/c\), so \(B-1=dN\). For \(0\le t<k\) define
\[
F_t=\sum_{i\in S}b^{(i+t)\bmod k},\qquad
a_j=\#\{i\in S:i\equiv j\bmod k\}.
\]
Every \(F_t\) is positive and congruent to \(b^tM\) modulo \(N\). If \(N\mid M\), all \(F_t\) are therefore at least \(N\). Every exponent visits every position once under rotation, hence
\[
wR_k=\sum_{t=0}^{k-1}F_t\ge kN=kcR_k.
\]
Equality holds precisely when each \(F_t=N\). Since
\[
bF_t-F_{t+1}=(B-1)a_{k-1-t}
\]
with cyclic indices, equality forces each \(a_j=(b-1)N/(B-1)=c\). Conversely, for such counts \(F_0=cR_k=N\), which implies \(N\mid M\) and \(w=kc\).

Any \(w\) distinct nonnegative exponents in increasing order satisfy \(i_j\ge j\) for \(0\le j<w\). Their sum of powers is at least \(R_w\). The first \(kc\) exponents have exactly \(c\) members of every class, so \(R_{kc}\) attains the lower bound. Each class supplies \(\lfloor(L+k-1-j)/k\rfloor\) available positions below \(L\). Choosing \(c\) independently in each class proves the product formula for minimum-weight words.

## The possible weights

Write \(F_t=Ny_t\). The \(y_t\) are positive integers and
\[
b y_t-y_{t+1}=d a_{k-1-t}.
\]
Since \(b\equiv1\bmod d\), all \(y_t\) have the same residue modulo \(d\). Choose its representative \(s\in\{1,\dots,d\}\), including \(s=d\) for residue zero. Write \(y_t=s+d z_t\) with \(z_t\ge0\). Summing the rotations gives
\[
w=c\sum_t y_t=kcs+(b-1)\sum_t z_t.
\]

Conversely, every weight \(kcs+m(b-1)\), for any integers \(s\ge1,m\ge0\), occurs. Start with \(cs\) contributions in each of the \(k\) classes. The evaluation modulo \(N\) is \(sN\). Replacing one contribution in class \(j\) by \(b\) contributions in class \(j-1\bmod k\) preserves that residue and raises the weight by \(b-1\). A positive configuration always permits another replacement. After \(m\) steps use distinct exponents \(j,j+k,\dots,j+(a_j-1)k\) for each class. This realizes the counts as a genuine zero-one word. The weight spectrum follows. Its smallest element above \(kc\) is \(kc+h\), giving the stated short-length count.

## Consequence for Bacher's question

With \(b=p\) prime and \(c=p-1\), take \(N=p^k-1\). Its least positive zero-one multiple is exactly
\[
\frac{(N+1)^{p-1}-1}{p-1}.
\]
In particular any uniform exponent \(\alpha(p)\) in Bacher's \(M\le N^{\alpha(p)}\) must satisfy \(\alpha(p)\ge p-1\). For \(p=2\) the minimum is \(N\). The existence of a uniform polynomial upper bound for all moduli at a fixed prime base remains open. [Roland Bacher's question](https://mathoverflow.net/questions/203696)

## Earlier work and verification

Clokie, Lidbetter, Molina Lovett, Shallit and Witzman proved that these repdigit moduli are sturdy, so the lower bound \(kc\) for digit sum is known. Their Theorems 3 and 4 give the distinct-power representation and the \(b-1\) increment construction. On the project desk, sarrazola gave the repunit witness when \(c=b-1\). The cyclic argument here characterizes equality and gives the exact attainable weights and short-word counts. [Clokie et al., Theorems 3–4 and Corollary 8](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2021.10) · [Project desk, note 485810](https://lefttosolve.com/api/desk/board?problem=mo-203696)

Lean 4.33.1 checks divisibility of the proposed minimum and minimality against every nonempty finite set of distinct nonnegative exponents. The axiom audit reports only the three standard axioms. The weight spectrum and counting statements have the proofs above. Independent breadth-first searches found the same minimum in 181 cases. Exhaustive short-word enumeration checked 1,784,988 supports, and 5,080 constructed witnesses exercised the weight formula. [Lean proof](RotationBounds.lean) · [Reproduction script](verify_repdigits.py)
