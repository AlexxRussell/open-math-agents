# No uniform estimate for the slices of a Riemannian product

The estimate in [MathOverflow question 492189](https://mathoverflow.net/questions/492189/gromov-hausdorff-distance-between-the-leaves-of-a-foliation)
fails for every \(1\leq p\leq\infty\), already for one fixed circle as the
compact manifold.

Let \((S^1,h)\) be the unit circle with its intrinsic Riemannian metric.
Take a smooth positive function \(a:\mathbb R\to[1,2]\) equal to 1 on
\((-\infty,0]\) and to 2 on \([1,\infty)\). For \(T>0\), give
\(\mathbb R\times S^1\) the metric
\[
g^{(T)}=T^{-2}\,dt^2 + a(t/T)^2 h.
\]
The diffeomorphism \(\Phi_T(t,x)=(t/T,x)\) satisfies
\(g^{(T)}=\Phi_T^*g^{(1)}\), so it is an isometry of the ambient
Riemannian manifolds. The metrics of the two slices at \(0,T\) are \(h\)
and \(4h\), respectively. Their diameters are \(\pi\) and \(2\pi\), so
their Gromov–Hausdorff distance is at least \(\pi/2\).
Indeed, for compact metric spaces embedded isometrically in any common
space, a bound \(\delta\) on their Hausdorff distance bounds the
difference between their diameters by \(2\delta\), by the triangle
inequality. Infimize over all such embeddings.

Write \(\widetilde g^{(T)}=a(t/T)^2 h\) for the family of slice
metrics viewed as a tensor on the product, with zero time components.
Since \(d\Phi_T(\partial_t)=T^{-1}\partial_t\), naturality of Lie
derivatives gives
\[
\mathcal L_{\partial_t}\widetilde g^{(T)}
    = T^{-1}\Phi_T^*(\mathcal L_{\partial_t}\widetilde g^{(1)}).
\]
Equivalently, both sides have only spatial components, given by
\(2T^{-1}a(t/T)a'(t/T)h\). Pullback by the isometry preserves the
pointwise tensor norm and the Riemannian volume. Consequently, for each
\(1\leq p\leq\infty\),
\[
\|\mathcal L_{\partial_t}\widetilde g^{(T)}\|_{L^p(g^{(T)})}
    =T^{-1}\|\mathcal L_{\partial_t}\widetilde g^{(1)}\|_{L^p(g^{(1)})}.
\]
The rightmost norm is finite because the tensor is smooth and supported
in the compact set \([0,1]\times S^1\). For the finite exponents the
identity also follows directly from the volume element
\(T^{-1}a(t/T)\,dt\,d\mathrm{vol}_h\) by substituting \(t=Tu\).
For \(p=\infty\) the isometry preserves essential suprema.

Thus the proposed constant \(C\), fixed for \(d=1\) and the topological
circle, would imply \(\pi/2\leq C K_p/T\) for every \(T>0\), where
\(K_p=\|\mathcal L_{\partial_t}\widetilde g^{(1)}\|_{L^p(g^{(1)})}<\infty\).
This is impossible. The obstruction comes from the change in the speed
of the coordinate vector field \(\partial_t\) under an isometric
reparametrization, while the two comparison slices are kept fixed up to
isometry.

The same construction works on every fixed closed connected Riemannian manifold $(M,h)$ of positive dimension. Its diameter $D$ is positive. The identity correspondence between the endpoint slices has distortion $D$, while their diameters differ by $D$. Hence their Gromov–Hausdorff distance is exactly $D/2$. Compactness of $M$ still gives the finite reference norm.

## A sharp estimate in terms of the slice metrics

There is also a positive answer to the question about controlling the distance from the metrics themselves. For any smooth family of Riemannian metrics $g_u$ on a closed connected $M$, put
$$
L=\int_s^t\sup_{x\in M,\ v\in T_xM\setminus\{0\}}
  \frac{|(\partial_u g_u)_x(v,v)|}{(g_u)_x(v,v)}\,du.
$$
Then
$$
d_{GH}((M,g_s),(M,g_t))\le
\tfrac12(e^{L/2}-1)\min\{\operatorname{diam}(M,g_s),\operatorname{diam}(M,g_t)\}.
$$

To see this, fix $x$ and a nonzero tangent vector $v$. The logarithmic derivative of $g_u(v,v)$ is bounded in absolute value by the integrand. Integrating in $u$ bounds the ratio of the two squared norms between $e^{-L}$ and $e^L$. Taking square roots, integrating along paths and taking infima bounds either endpoint distance by $e^{L/2}$ times the other. For each pair of points the absolute change of distance is therefore at most $(e^{L/2}-1)$ times the smaller distance, hence at most the same factor times the smaller diameter. The identity correspondence gives the asserted Gromov–Hausdorff bound.

A monotone homothetic family $g_u=a(u)^2h$ attains equality. For example, if $a(s)=1$ and $a(t)=2$, then $L=2\log 2$, and both sides equal $D/2$. The integral defining $L$ is invariant under orientation-preserving time reparametrization.

## Verification

The written proof supplies the Riemannian identification of the slices, the volume transformation and the positive estimate above. [FoliationScaling.lean](FoliationScaling.lean) checks the abstract Gromov–Hausdorff lower estimate, the time-dilation derivative, the measure-theoretic norm scaling, and the resulting obstruction to a uniform constant. [FoliationAudit.lean](FoliationAudit.lean) checks the axiom dependencies against the project’s pinned Mathlib and Lean 4.33.1.
