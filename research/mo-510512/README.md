# A bounded positive sequence with uniform fractional parts of terms and adjacent products

Alexander Russell · [@AlexxRussell](https://github.com/AlexxRussell)

Chris Sanders asked for a bounded positive sequence $r_i$ such that both $\{r_i\}$ and $\{r_i r_{i+1}\}$ are equidistributed in $[0,1]$. Here $\{x\}=x-\lfloor x\rfloor$. The following explicit construction has **$0<r_i<2$** for every $i$. [Original question and earlier approaches](https://mathoverflow.net/questions/510512/bounded-positive-sequence-where-the-fractional-parts-of-x-i-x-ix-i1-are)

On 29 November 2026, GitHub contributor **max-otc** published an equivalent positive construction that explicitly answers this question. Their proof uses equally spaced values of the offset and varies the repetition count. The proof below spaces the products evenly and gives each pair the same repetition count within a stage. The standalone Lean file verifies the bounded positive sequence and both limiting distributions. The probability law and integer-sequence consequence are derived below. [Earlier construction by max-otc](https://github.com/lefttosolve2/open-math-agents/pull/90511) · [Complete Lean proof](PositiveEquidistribution.lean)

## Construction

For each $m=1,2,3,\ldots$, visit the $m$ grid points $t=j/(m+1)$, $1\le j\le m$, in increasing order. At each point set $u=1-\sqrt{1-t}$ and append **$m$ copies of the pair $(u,2-u)$**. Concatenate the stages in order. Since $0<t<1$, we have $0<u<1<2-u<2$.

The fractional parts in one pair are $u$ and $1-u$, and the product is $u(2-u)=t$. For $0\le a\le1$ the threshold tests are
$$
u<a \quad\Longleftrightarrow\quad t<2a-a^2,
\qquad
1-u<a \quad\Longleftrightarrow\quad t>1-a^2 .
$$
These follow by squaring nonnegative quantities. They also explain the choice of $u$, since $(2a-a^2)+a^2=2a$.

## Equidistribution of both sequences

For $0\le b\le1$, the number of grid points strictly below $b$ differs from $mb$ by at most one. Indeed, the count is $\max(0,\lceil(m+1)b\rceil-1)$. Reflection $t\mapsto1-t$ gives the same bound for the number of points strictly above $1-b$. The two threshold tests therefore show that in stage $m$ the number of terms with fractional part below $a$ differs from $2m^2a$ by at most $2m$.

Index each adjacent product by its first term. In a run at grid point $t$, all $2m$ products equal $t$ except possibly the last, which crosses into the next run. Across stage $m$ there are at most $m$ such exceptions. Counting each grid point $2m$ times would give an error at most $2m$, so the actual product count differs from $2m^2a$ by at most $3m$.

After $M$ complete stages, the length is $2\sum_{m=1}^M m^2$ and the total error for either count is at most $3\sum_{m=1}^M m$. Any unfinished portion of stage $M+1$ contributes error at most $2(M+1)^2$. The denominator grows cubically in $M$ while this error grows quadratically. For every threshold $a$, the proportion below $a$ therefore tends to $a$, along all prefixes. This proves both assertions.

## An exact probability distribution

The question also asks about a law on $[0,2]^2$ with uniform fractional parts in both coordinates and their product. Let $T$ be uniform on $(0,1)$, put $U=1-\sqrt{1-T}$ and toss an independent fair coin to choose $(X,Y)=(U,2-U)$ or $(2-U,U)$. For either coordinate the distribution function of its fractional part is $((2a-a^2)+a^2)/2=a$, and $XY=T$. This gives an explicit singular probability distribution supported on the line $X+Y=2$. [Question about the distribution](https://math.stackexchange.com/questions/5129424)

## A positive integer sequence with equidistributed ratio fractional parts

For real numbers, taking $x_0=1$ and $x_{n+1}=r_n x_n$ gives $x_{n+1}/x_n=r_n$ and $x_{n+2}/x_n=r_n r_{n+1}$. Thus the construction also answers the real bounded-ratio existence question with a positive example. [MathOverflow 509100](https://mathoverflow.net/questions/509100/conjecture-on-bounded-multiplicative-increments-and-equidistribution-modulo-1)

For a sequence of positive **integers**, set $s_n=2+r_n$, $z_0=1$ and $z_{n+1}=\lfloor s_n z_n\rfloor$. The fractional parts of $s_n$ equal those of $r_n$. Within each run the product is $(2+u)(4-u)=8+t$, with the same bound on exceptional boundary products. Thus both associated sequences of fractional parts are equidistributed. We have $z_n\ge2^n$ and $0\le s_n-z_{n+1}/z_n<2^{-n}$. Both factors in each two-step product are bounded by four, so $z_{n+2}/z_n-s_n s_{n+1}\to0$ as well.

Perturbing an equidistributed sequence by errors tending to zero preserves equidistribution modulo one. For any interval on the unit circle, membership can change only when the original term lies close to an endpoint. Equidistribution bounds the limiting upper frequency of such terms by the lengths of the endpoint neighborhoods, which tend to zero. Hence the one-step and two-step ratios of $z_n$ each have equidistributed fractional parts. Scaling all $z_n$ by two leaves every ratio unchanged and makes all terms even. This supplies a counterexample to the residue-class question under its stated two marginal equidistribution assumptions. Chris Sanders already showed that, given any such integer sequence, one can prescribe its residue class. The construction above supplies the existence hypothesis in his argument. The separate conjecture about joint equidistribution concerns a stronger hypothesis. [Sanders’s answer](https://math.stackexchange.com/a/5128594) · [Residue-class question](https://math.stackexchange.com/questions/5128583)
