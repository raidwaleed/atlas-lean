# The scaled truncated mass-action intensities have bounded derivatives uniformly in the system size

Let $A^V_k$, for real $V \ge 1$ and $k = 1, \ldots, K$, be the scaled truncated mass-action intensities of [Euler tau-leaping under the classical scaling](euler-tau-leaping-under-classical-scaling.md), $A^V_k(x) = V^{-1}\lambda^V_k(Vx)$, built from a fixed network, fixed rate constants $d_k > 0$ and a fixed cutoff $\gamma$.

**Lemma.** Each $A^V_k$ is a $C^\infty$ function on $\mathbb R^d$ that vanishes outside the support of $\gamma$, and for every $k$ and every multi-index $\alpha \in \mathbb Z^d_{\ge 0}$ there is a constant $L_{k,\alpha} > 0$, independent of $V \ge 1$, such that

$$
\sup_{x \in \mathbb R^d} \bigl| D^\alpha A^V_k(x) \bigr| \le L_{k,\alpha}.
$$

In particular the functions $A^V_k$, $V \ge 1$, are bounded and Lipschitz with constants that do not depend on $V$.

## Depends on

- [Euler tau-leaping for a reaction network under the classical scaling](euler-tau-leaping-under-classical-scaling.md)

## Proof depends on

- [Euler tau-leaping for a reaction network under the classical scaling](euler-tau-leaping-under-classical-scaling.md): the definitions of $\lambda^V_k$, $c^V_k=d_kV^{1-|\nu^s_k|}$ with $|\nu^s_k|=\nu^s_k\cdot\mathbf 1$, and $A^V_k(x)=V^{-1}\lambda^V_k(Vx)$; as the product has $|\nu^s_k|$ factors, $\prod_\ell\prod_{0\le j<\nu^s_{k\ell}}(Vx_\ell-j)=V^{|\nu^s_k|}p_V(x)$ with $p_V(x)=\prod_\ell\prod_{0\le j<\nu^s_{k\ell}}(x_\ell-j/V)$, so $A^V_k(x)=V^{-1}\gamma(x)\,d_kV^{1-|\nu^s_k|}V^{|\nu^s_k|}p_V(x)=d_k\,\gamma(x)\,p_V(x)$, by the finite-product and power rules $\prod_j(Vy_j)=V^{m}\prod_jy_j$ for $m$ factors and $V^{-1}V^{1-|\nu^s_k|}V^{|\nu^s_k|}=1$ (Mathlib, `Finset.prod_mul_distrib`, `Finset.prod_const`, `zpow_add₀`); and $\gamma$ is $C^\infty$ with compact support.
- [Shifted falling-factorial products have coefficients bounded uniformly in the step](shifted-falling-factorials-have-uniformly-bounded-coefficients.md): $p_V=\sum_{\beta\le\nu^s_k}c_\beta(V)x^\beta$ with $\sum_\beta|c_\beta(V)|\le\prod_\ell\nu^s_{k\ell}!$ for all $V\ge1$.
- Products of $C^\infty$ functions are $C^\infty$ and monomials are $C^\infty$ (Mathlib, `ContDiff.mul`, `ContDiff.pow`, and for the coordinates of $\mathbb R^d$ as a Euclidean space the continuous linear projections `EuclideanSpace.proj` with `ContinuousLinearMap.contDiff`), and the iterated derivatives of a $C^\infty$ function are continuous (Mathlib, `ContDiff.continuous_iteratedFDeriv`); a product with a compactly supported factor is compactly supported, and so are its iterated derivatives (Mathlib, `HasCompactSupport.mul_left`, `HasCompactSupport.iteratedFDeriv`); a continuous compactly supported function is bounded (Mathlib, `Continuous.bounded_above_of_compact_support`).
- $D^\alpha$ is linear (Mathlib, `iteratedFDeriv_sum_apply`, `iteratedFDeriv_const_smul_apply`), and $|D^\alpha f(x)|$ is at most the norm of the iterated derivative of order $|\alpha|$ at $x$, which it evaluates at unit vectors (Mathlib, `ContinuousMultilinearMap.le_opNorm`).
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the segment $t\mapsto x+t(y-x)$ has velocity $y-x$ (Mathlib, `hasDerivAt_id`, `HasDerivAt.smul_const`, `HasDerivAt.const_add`), so by the chain rule $t\mapsto A^V_k(x+t(y-x))$ has derivative $dA^V_k(z)[y-x]$ at $z=x+t(y-x)$; and $dA^V_k(z)[v]=\langle\nabla A^V_k(z),v\rangle$ for the gradient, the vector representing the derivative (Mathlib, `hasFDerivAt_iff_hasGradientAt`, `InnerProductSpace.toDual_symm_apply`).
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|\nabla A^V_k\cdot(y-x)|\le|\nabla A^V_k|\,|y-x|$, and $|\nabla A^V_k|\le\sqrt d\max_iL_{k,e_i}$ for the Euclidean norm (Mathlib, `EuclideanSpace.norm_eq`).
- [Bounding displacement by elapsed time](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/mean-value-bound-on-a-segment/bounding-displacement-by-elapsed-time.md), for the Lipschitz bound along the segment from $x$ to $y$.

## Expansion

- Formalize the statement, derived here.

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, "Error analysis of tau-leap simulation methods", *Ann. Appl. Probab.* 21 (2011), 2226–2262, <https://doi.org/10.1214/10-aap756>; read in the Institute of Mathematical Statistics' electronic reprint of the article, posted as arXiv:0909.4790v3, <https://arxiv.org/abs/0909.4790v3>, with the reprint's page numbers: the definitions of §2.1 and §2.2, pp. 6–9. The source states (2.7) with a single constant for all multi-indices and without proof (p. 9); this per-multi-index bound is derived here.
