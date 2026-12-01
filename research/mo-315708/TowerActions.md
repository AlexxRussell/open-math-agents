# Uniform degree bounds from transitive intermediate fields

Call a nonzero root of an integer polynomial with coefficients in
$\{-1,0,1\}$ a signed root. For two such roots $a,b$ write

$$
r=[\mathbb Q(a):\mathbb Q],\quad s=[\mathbb Q(b):\mathbb Q],\quad
D=[\mathbb Q(a,b):\mathbb Q],\qquad R(a,b)=\frac{D}{rs}.
$$

The two signed polynomials may differ. Padding by powers of $X$ allows both
roots to occur at the same polynomial degree. [Dimitrov's question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## Bounded-index intermediate fields

**Theorem.** Fix an integer $B\geq1$. Suppose $a,b$ are multiplicatively
independent signed roots, $r\geq s$, and
$\mathbb Q\subseteq K_0\subseteq\mathbb Q(a)$ with
$\ell=[\mathbb Q(a):K_0]\leq B$. Put $t=[K_0:\mathbb Q]$. If $t\geq3$,
assume the Galois group of a normal closure of $K_0$ acts triply transitively
on the $t$ embeddings of $K_0$ over $\mathbb Q$. Then

$$
R(a,b)\ \geq\ \frac{1}{2B^2}
$$

except for finitely many ordered pairs $(a,b)$. Consequently the ratios
have a uniform positive lower bound depending only on $B$.

**Proof.** Work in a finite normal closure of $L=\mathbb Q(a,b)$ and let
$G$ be its Galois group. Let $X,Y$ denote the conjugate sets of $a,b$.
For $y\in Y$, let $S_y\subseteq X$ consist of the $x$ such that
$(x,y)$ lies in the $G$-orbit of $(a,b)$. The orbit has size $D$,
since an embedding of $L$ is determined by the images of $a,b$, and all
its embeddings extend to the normal closure. The sets $S_y$ are equivariant
and have common size $k=D/s$. In particular $R(a,b)=k/r$.

A conjugate of $a$ determines an embedding of $\mathbb Q(a)$. Group these
embeddings by their restrictions to $K_0$, obtaining $t$ blocks of
$\ell$ elements. Let $T_y$ be the set of blocks which meet $S_y$.
These sets are equivariant and all have the same positive size $h$.
The action of $G$ on the blocks has the required transitivity, since its
restriction onto the normal closure of $K_0$ is surjective. We treat the
sets $T_y$ as indexed by $y$, retaining repeats.

If $t\leq2$, the tower law gives $R(a,b)\geq1/r\geq1/(2B)$.
If $h=t$, then $k\geq t$ and $R(a,b)\geq1/\ell$. If $h=1$, then
$k\leq\ell$. Both relative degrees
$[L:\mathbb Q(b)]=k$ and $[L:\mathbb Q(a)]=ks/r$ are at most $B$.
The finiteness lemma below applies to this case.

It remains to treat $2\leq h<t$. Fix a block $z$. Every block belongs
to the same number of the $T_y$, so exactly $sh/t$ indices $y$ satisfy
$z\in T_y$. Delete $z$ from those sets. On the remaining $t-1$ blocks
we get indexed subsets of size $h-1$. The stabilizer of $z$ is doubly
transitive there. Thus each point occurs in the same positive number
$u$ of indexed subsets, and every two distinct points occur together
in the same number $\lambda$. Counting incidences with a second point
through a given point gives

$$
\lambda(t-2)=u(h-2).
$$

Since $h<t$, this implies $u>\lambda$. If $N$ is the real
point-by-index incidence matrix, its row Gram matrix is

$$
NN^{\mathsf T}=(u-\lambda)I+\lambda J,
$$

where $J$ is the all-ones matrix. It is positive definite, so $N$ has
rank $t-1$ and at least $t-1$ columns. Therefore

$$
\frac{sh}{t}\geq t-1,\qquad
R(a,b)=\frac{k}{\ell t}\geq\frac{h}{\ell t}
\geq \frac{t-1}{\ell^2 t}\geq\frac{1}{2B^2}.
$$

The third inequality uses $s\leq r=\ell t$.
Every exceptional pair has positive ratio, so taking the minimum over
the finite exceptional set and $1/(2B^2)$ proves the uniform bound.

## Reciprocal specialization

Suppose the minimal polynomial of the larger-degree generator $a$ is
reciprocal, so $a^{-1}$ is a conjugate. This holds in particular if $a$
is a root of an irreducible reciprocal signed polynomial. Independence
implies $a$ is not a root of unity, so $a\ne a^{-1}$. Sending $a$ to
$a^{-1}$ induces an automorphism of $\mathbb Q(a)$ fixing
$K_0=\mathbb Q(a+a^{-1})$. Since $a$ satisfies
$X^2-(a+a^{-1})X+1=0$, its relative degree over $K_0$ is exactly two.
The embeddings of $K_0$ index the inverse pairs $\{x,x^{-1}\}$ of
conjugates of $a$. If the induced action on those pairs is triply
transitive, the theorem applies with $B=2$ and bounds the ratio from below
by $1/8$ outside a finite set. For one or two pairs the same lower bound
follows from the degree alone.

There is a sharper estimate under stronger permutation hypotheses.
Suppose $t\geq6$, the action on the inverse pairs contains $A_t$, and
the kernel of that action contains the group of all even products of
swaps within the pairs. In particular these hypotheses hold for the full
signed permutation group $C_2^t\rtimes S_t$. Then outside a finite set,

$$
R(a,b)\ \geq\ 1-\frac1t.
$$

Indeed, let $p$ be the number of inverse pairs wholly contained in
$S_y$ and $q$ the number meeting $S_y$ in one element.
The map $y\mapsto S_y$ is equivariant, so the orbit of $S_y$ has size
at most $s\leq2t$. The $A_t$ action on blocks is transitive on the
assignments of these three block types (whole, singleton, empty).
To see this, a permutation carrying one assignment to another can
have its parity changed by a swap within a type of size at least two.
Such a type exists because $t\geq6$.

If $q<t$, the even swaps permit every orientation on the $q$ singleton
pairs, since a swap on another pair can correct the parity without
changing the chosen subset. Thus the full orbit size is

$$
2^q\binom{t}{q}\binom{t-q}{p}.
$$

If $q=t$, the even swaps alone produce $2^{t-1}>2t$ subsets, so this
case is impossible. If $2\leq q<t$, the displayed size is at least
$4t>2t$. If $q=1$, the size is at most $2t$ only when
$p=0$ or $p=t-1$. If $q=0$, the inequality
$\binom{t}{2}>2t$ excludes $2\leq p\leq t-2$.
The possibility $p=q=0$ is excluded since $S_y$ is nonempty. Hence

$$
|S_y|\in\{1,\,2,\,2t-2,\,2t-1,\,2t\}.
$$

In the first two cases both relative degrees in $L$ are at most two,
because $s\leq r$, and the finiteness lemma applies. In the other cases
$R(a,b)=|S_y|/(2t)\geq1-1/t$. In particular, along families with these
permutation actions and $t$ tending to infinity, $R(a,b)$ tends to one
because $D\leq rs$.

## Finiteness for bounded relative compositum degrees

**Lemma.** Fix $B\geq1$. There are only finitely many ordered pairs of
multiplicatively independent signed roots whose two relative degrees in
their compositum are at most $B$.

Let $a$ be a signed root of degree $r$ with monic minimal polynomial
$f\in\mathbb Z[X]$. Choose a monic signed polynomial $P$ vanishing at
$a$, removing its initial power of $X$ if needed. Then $f\mid P$,
and the reciprocal $Q(X)=X^{\deg P}P(X^{-1})$ has constant term one and
coefficients of absolute value at most one. For $0<\rho<1$, each
root $\alpha$ of $f$ satisfies

$$
\max(1,|\alpha|)\leq \rho^{-1}\max(1,\rho|\alpha|).
$$

All the factors $\max(1,\rho|\alpha|)$ from the remaining roots of $P$
are at least one. Jensen's formula, concavity of the logarithm and
Parseval's identity give

$$
\log M(f) \leq r\log(1/\rho)
+\int_0^{2\pi}\log |Q(\rho e^{i\theta})|\,\frac{d\theta}{2\pi}
\leq r\log(1/\rho)-\tfrac12\log(1-\rho^2).
$$

The second inequality uses
$\int |Q(\rho e^{i\theta})|^2\,d\theta/(2\pi)\leq
\sum_{j\geq0}\rho^{2j}$.
Set $\rho^2=r/(r+1)$. Then $r\log(1/\rho)\leq1/2$, and the absolute
logarithmic height satisfies

$$
h(a)=\frac{\log M(f)}r\leq\frac{1+\log(r+1)}{2r}.
$$

The product-height theorem of Amoroso and David gives an absolute
$C>0$ such that $h(a)h(b)\geq C/(D(\log(3D))^{212})$ for a
multiplicatively independent pair. The exponent is $2\kappa(2)$
with $\kappa(2)=3(3!)^2-2=106$.
[Amoroso and David, Theorem 1.6](https://doi.org/10.1515/crll.1999.058)

The relative degree hypotheses imply $D/B\leq r,s\leq D$.
Combining the inequalities gives

$$
4CD\ \leq\ B^2(1+\log(D+1))^2(\log(3D))^{212}.
$$

For fixed $B$, this bounds $D$. All conjugates of a signed root have
modulus less than two, since the leading term of its monic signed
polynomial dominates the sum of the others at $|z|\geq2$.
For bounded algebraic degree, the elementary symmetric functions of
these conjugates bound every integer coefficient of the minimal
polynomial. There are therefore finitely many possible $a,b$.

The lemma also rules out an unbounded-degree family where both
generators always lie in the same field and generate it, or where
both relative compositum degrees are bounded. The tower theorem extends
the restriction to the indicated intermediate-field actions without
any upper bound on the two relative degrees. The argument leaves the
uniform question for unrestricted signed roots open.
