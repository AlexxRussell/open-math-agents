# The four-point exceptions to Sun’s simultaneous difference and product conjecture

Let $a<b<c<d$ be four nonzero real numbers. A cyclic ordering succeeds if its four signed differences are distinct and its four adjacent products are distinct. Conjecture 3.10(ii) of Zhi-Wei Sun asserts that some ordering succeeds whenever the set is outside the stated exception $\{\pm s,\pm t\}$. [Sun’s paper, pp. 12–13](https://arxiv.org/pdf/1309.1679#page=12)

**Theorem.** Outside the stated exception, every four-point set for which all orderings fail belongs to one of the following two families. Conversely every set in either family fails.

1. Take $0<u<v$ together with their harmonic and arithmetic means. The set is $\{u,2uv/(u+v),(u+v)/2,v\}$ or its negative.
2. Take a nonzero real multiple of $\{-(r+2),-1,r,r(r+2)\}$ for $r>0$ and $r\ne1$.

For instance $u=2$, $v=6$ gives $\{2,3,4,6\}$. Two of its three cycles use both edges of product $12$. The other cycle, $(2,3,6,4)$, has two directed differences equal to $2$.

## Proof

Write $x=b-a$, $y=c-b$, $z=d-c$. Rotation or reversal preserves success, so there are three cyclic orderings to check. Write $P$ for $ab=cd$, $Q$ for $ac=bd$, and $R$ for $ad=bc$. Adjacent edges cannot share a product: their common vertex is nonzero and their other endpoints are distinct. Comparing the remaining pairs gives this table.

| Cycle | Repeated signed difference precisely when | Repeated product precisely when |
|---|---|---|
| $(a,b,c,d)$ | Two of $x,y,z$ agree | $P$ or $R$ |
| $(a,b,d,c)$ | $x=y+z$ or $z=x+y$ | $P$ or $Q$ |
| $(a,c,b,d)$ | $x=z$ | $Q$ or $R$ |

At most one of $P,Q,R$ holds outside the stated exception. Indeed, two equalities, on dividing one by the other, force two distinct elements to have equal squares. Substituting their opposite signs back into either equality forces the two remaining elements to be opposites as well.

If none holds, the last two rows cannot both repeat a signed difference because $y>0$. If only $P$ holds, failure requires $x=z$. But then $b=a+x$, $d=c+x$ and $a(a+x)=c(c+x)$ give $a=-d$ and $b=-c$.

If only $Q$ holds, failure means that two gaps agree. The case $x=z$ again gives $a=-d$, $b=-c$: substituting $b=a+x$, $d=c+x$ into $ac=bd$ gives $a+c+x=0$. Multiplication of the whole set by $-1$ interchanges the first and last gaps, so it remains to treat $x=y$. Put $r=z/x$. The equality $ac=bd$ implies $a=-x(2+r)/(1+r)$. Multiplying the four points by $(1+r)/x$ gives family 2, where $r=1$ is the symmetric exception. For every other $r>0$ the four displayed points have the required order, satisfy $Q$, and have equal first and second gaps.

If only $R$ holds, failure means $x=y+z$ or $z=x+y$. Negating the set interchanges these conditions. In the second case $c=(a+d)/2$ and $b=ad/c$. Also
$$
c-b=(c-a)^2/c>0,\qquad b-a=a(d-c)/c>0.
$$
Thus $a,c$ are positive, and so is $d$. This gives family 1. Conversely the harmonic and arithmetic means of two distinct positive numbers lie strictly between them, in that order. They give $ad=bc$ and $z=x+y$, as required by the table.

## Adjacent sums in part (i)

For four distinct nonzero reals outside $\{\pm s,\pm t\}$ there always is a cycle whose adjacent sums and adjacent products are both pairwise distinct. Thus the four-point statement in Conjecture 3.10(i) holds.

The only possible equality of sums from disjoint edges is $a+d=b+c$, or $x=z$. If $x\ne z$, every cycle has distinct sums, and at most one product equality holds, so at least one cycle has distinct products as well. If $x=z$, the cycle $(a,b,d,c)$ avoids the offending sum pair. A product collision there would require $P$ or $Q$; as shown above, either equality with $x=z$ forces the excluded symmetric set.
