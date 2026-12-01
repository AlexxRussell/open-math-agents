# Field-degree ratios from doubly and triply transitive Galois actions

Let $a,b$ be algebraic numbers, not necessarily roots of signed polynomials. Write $r=[\mathbb Q(a):\mathbb Q]\ge s=[\mathbb Q(b):\mathbb Q]$, $D=[\mathbb Q(a,b):\mathbb Q]$, and suppose $r\ge4$. Let $G$ be the Galois group of a common finite normal closure, acting on the $r$ conjugates of $a$. Only its permutation action on these conjugates matters.

1. If $r>s$ and this action is doubly transitive, then $D=rs$.
2. If $r=s$ and the action is triply transitive, then $D/(rs)$ is one of $1/r$, $1-1/r$ or $1$. The first value holds exactly when $\mathbb Q(a)=\mathbb Q(b)$.
3. If the action contains the natural alternating group $A_r$, both conclusions hold, including at $r=4$.

Consequently the answer to Dimitrov’s uniform-lower-bound question is positive for independent signed roots whose larger-degree generator has a triply transitive Galois action. In fact all but finitely many such pairs have ratio at least $1-1/r$. Along any sequence with $r$ tending to infinity, the ratios tend to one. The same conclusion holds for actions containing $A_r$. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## Conjugate pairs as an incidence matrix

Let $X$ and $Y$ be the conjugate sets of $a$ and $b$. Each embedding of $\mathbb Q(a,b)$ gives a distinct pair in $X\times Y$. These $D$ pairs form the orbit of $(a,b)$, since embeddings extend to the normal closure. For $y\in Y$, let $S_y$ be the conjugates $x$ occurring with $y$. All $S_y$ have a common positive size $k=D/s$ and $g S_y=S_{gy}$. The ratio in question is $k/r$. Repeated subsets retain their separate indices in $Y$.

The following elementary rank argument also applies to repeated subsets. Suppose $v$ points have $b_0$ indexed subsets, each of size $1\le h<v$. Suppose every point occurs equally often, say $u>0$ times, and every pair of distinct points occurs equally often, say $\lambda$ times. Counting a second point in a subset through a fixed first point gives $\lambda(v-1)=u(h-1)$, so $u>\lambda$. If $N$ is the real point-by-subset incidence matrix, then
$$
NN^\mathsf{T}=(u-\lambda)I+\lambda J
$$
where $J$ is the all-ones matrix. This is positive definite, hence $b_0\ge v$.

Under double transitivity the $S_y$ have these uniform point and pair counts. If $k<r$, the rank argument gives $s\ge r$. This proves the first assertion.

Now let $r=s$ and assume triple transitivity. The cases $k=1,r$ already give two of the listed values. If $2\le k<r$, fix a point $x$. Exactly $k$ indexed subsets contain $x$, by transitivity and counting incidences. Delete $x$ from each of them. On the remaining $r-1$ points the resulting subsets have size $k-1$, strictly between zero and $r-1$. Each remaining point appears equally often and at least once, since all pairs occur equally often and $k\ge2$. Each remaining pair occurs equally often by triple transitivity on the original points. Applying the rank argument gives $k\ge r-1$, so $k=r-1$. Finally $k=1$ gives $D=s=r$, which is equivalent by the tower law to the two subfields being equal.

## A binomial divisor for subset-transitive actions

If the action is transitive on the $k$-element subsets of $X$, every such subset occurs equally often among the $S_y$. Therefore $\binom{r}{k}$ divides $s$. The equivariant counting step is proved in Lean for abstract finite point and index sets. [Lean proof](SubsetOrbit.lean)

The natural action of $A_r$ is transitive on subsets of each size. For $1\le k<r$, an odd permutation carrying one subset to another can be corrected by a transposition within the target subset or its complement, one of which has size at least two. The smallest interior binomial coefficient for $2\le k\le r-2$ is $\binom r2>r$; at $k=1,r-1$ it is $r$. This gives the third assertion directly.

For the signed-root consequence, the height bound and the theorem of Amoroso and David give only finitely many multiplicatively independent signed-root pairs generating the same field. Outside this finite set the two remaining ratios are at least $1-1/r$. The degrees $r\le3$ also have the elementary bound $D/(rs)\ge 1/r$. Together these imply a uniform positive lower bound for the indicated class. [Height and finiteness proof](SignedFactorHeight.md)
