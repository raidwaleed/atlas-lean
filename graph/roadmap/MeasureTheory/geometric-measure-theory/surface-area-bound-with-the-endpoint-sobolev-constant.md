# Exterior collars transfer the Sobolev constant to surface area

Fix $n\ge2$, put $q=n/(n-1)$ and let $C>0$ be any constant for which the homogeneous endpoint Sobolev inequality

$$
\|u\|_{L^q(\mathbb R^n)}\le C\int_{\mathbb R^n}|\nabla u|\,dx
$$

holds for all real $u\in W^{1,1}(\mathbb R^n)$. Here the integral uses the Euclidean length of the weak gradient and Lebesgue measure. Then **the same $C$** satisfies

$$
|\Omega|^{(n-1)/n}\le C\,\mathcal H^{n-1}(\partial\Omega)
$$

for every bounded domain $\Omega\subset\mathbb R^n$ with smooth boundary. Here $|\Omega|$ is volume and $\mathcal H^{n-1}$ is normalized to give ordinary Euclidean surface area.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [The space $L^p$ of a measure](../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Has Smooth Boundary](../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Euclidean Volume](../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Normalized Hausdorff measure](../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)
- [Lebesgue integral](../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Weak gradient of the exterior distance cutoff](weak-gradient-of-the-exterior-distance-cutoff.md)
- [One-sided collar volume and surface area](one-sided-collar-volume-and-surface-area.md)

## Proof depends on

- [Monotonicity of the integral almost everywhere](../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Integral of a constant on a set](../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Proof sketch

For $\varepsilon>0$ put $d(x)=\operatorname{dist}(x,\Omega)$, $A_\varepsilon=\{x:0<d(x)<\varepsilon\}$ and $u_\varepsilon=\max\{1-d/\varepsilon,0\}$. This cutoff is one on $\overline\Omega$, zero where $d\ge\varepsilon$, and compactly supported since $\Omega$ is bounded. It is $1/\varepsilon$-Lipschitz, so it belongs to $W^{1,1}(\mathbb R^n)$, and its weak gradient agrees almost everywhere with the classical gradient, whose Euclidean length is at most $1/\varepsilon$. At differentiability points where the value is zero or one the gradient vanishes, since those are global extrema. Hence $|\nabla u_\varepsilon|\le\varepsilon^{-1}\mathbf 1_{A_\varepsilon}$ almost everywhere, and the assumed inequality gives

$$
|\Omega|^{1/q}\le\|u_\varepsilon\|_q\le C\int|\nabla u_\varepsilon|\,dx\le C\,\frac{|A_\varepsilon|}{\varepsilon}.
$$

As $\varepsilon\downarrow0$, the volume of the **one-sided** collar $A_\varepsilon$ divided by its width tends to $\mathcal H^{n-1}(\partial\Omega)$: in outward normal coordinates the volume Jacobian tends uniformly to one. Since $1/q=(n-1)/n$, this is the stated bound, with the same $C$. The upper bound on the gradient of the cutoff is enough; no equality is needed.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 (PDF of 20 September 2026), [§3.1, Remark 3.9, exterior distance cutoff, p. 67](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=70); [gradient estimate, collar limit and transfer of the constant, p. 68](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=71). The exponent on the volume is $(n-1)/n$ as in the displayed estimate before the limit, not the reciprocal printed immediately after it.

## Related topics

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): its endpoint is the input inequality.
- [Isoperimetric inequality](../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/isoperimetric-inequality.md): a planar sharp bound with a circle equality criterion, rather than this implication.
