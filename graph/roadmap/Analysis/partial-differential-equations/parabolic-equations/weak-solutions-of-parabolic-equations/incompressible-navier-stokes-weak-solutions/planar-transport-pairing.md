# Skew symmetry of planar transport with an $L^4$ drift

Let $U\subseteq\mathbb R^2$ be any open set and $m\ge 1$ an integer. Write
$X=H^1_0(U;\mathbb R^m)$ for the closure of $C_c^\infty(U;\mathbb R^m)$
in the full $H^1$ norm. Use Lebesgue measure on $U$, Euclidean norms on
vectors and the Frobenius norm on weak gradients
$(\nabla v)_{ij}=\partial_j v_i$.

For $a\in L^4(U;\mathbb R^2)$ and $v,w\in X$, the integral

$$
T(a,v,w)=\int_U ((\nabla v)a)\cdot w\,dx
$$

converges absolutely. It defines a jointly continuous trilinear form on
$L^4(U;\mathbb R^2)\times X\times X$ with

$$
|T(a,v,w)|\le \|a\|_4\|\nabla v\|_2\|w\|_4
\le 2^{-1/4}\|a\|_4\|\nabla v\|_2
       (\|w\|_2\|\nabla w\|_2)^{1/2}.
$$

For a fixed drift $a$, the identity $T(a,v,w)=-T(a,w,v)$ holds for all
$v,w\in X$ if and only if $a$ is distributionally divergence-free in $U$:

$$
\int_U a\cdot\nabla\varphi\,dx=0
\qquad\text{for every }\varphi\in C_c^\infty(U;\mathbb R).
$$

No boundary condition on $a$ or divergence constraint on $v,w$ is imposed.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak partial derivative on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Weak divergence on a set](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Planar Ladyzhenskaya inequality for zero-trace fields](planar-ladyzhenskaya.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Hölder's inequality for nonnegative functions](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [A smooth compactly supported cutoff](../../../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Expansion

The remaining results are the boundedness of $(a,w)\mapsto |a||w|$ from
$L^4(U;\mathbb R^2)\times X$ to $L^2(U)$ and the factorisation of scalar
test functions as dot products of two $\mathbb R^m$-valued test functions.

## Sources

[Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
and [weak divergence on a set](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
supply the closure and distributional conventions only. The transport
estimate and skew-symmetry criterion are derived here.
