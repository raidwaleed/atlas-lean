# Closure domain and every invisible direction for a singular form

Let $I=[0,1]$, let $m$ be Lebesgue measure on $I$, and let $\nu=w\,m+\nu_s$
be the Lebesgue decomposition of a finite positive Borel measure, with
$\nu_s\perp m$. Put $\mu=(1+w)m$ and use complex $L^2$ spaces. On the
continuous representatives in $H=L^2(I,m)$ set

$$
q(f)=\int_I |f|^2\,d\nu,\qquad \|f\|_q^2=\|f\|_H^2+q(f).
$$

In the diagonal identification of the form-norm completion with
$L^2(I,\mu)\oplus L^2(I,\nu_s)$, the unique continuous extension $J$
of the inclusion into $H$ satisfies

$$
J(u,v)=[u]_m,\qquad \ker J=\{0\}\oplus L^2(I,\nu_s).
$$

For each $v\in L^2(I,\nu_s)$ there is a sequence $(f_n)$ in
$C(I;\mathbb C)$ that is Cauchy in the form norm, tends to zero in $H$
and converges in the completion to $(0,v)$. Conversely every such
form-Cauchy sequence tending to zero in $H$ converges in the completion
to a unique $(0,v)$, with

$$
\lim_{n\to\infty} q(f_n)=\lim_{n\to\infty}\|f_n\|_q^2=\|v\|_{L^2(I,\nu_s)}^2.
$$

This description includes singular measures without atoms. The form is
closable in $H$, meaning that all these sequences tend to zero in the
form norm, if and only if $\nu\ll m$. In that case its closure has

$$
D(\bar q)=L^2(I,\mu)\subseteq H,\qquad
\bar q(u)=\int_I w|u|^2\,dm.
$$

## Depends on

- [Diagonal density for a measure-defined quadratic form on an interval](diagonal-density-for-a-measure-defined-quadratic-form-on-an-interval.md), for the identification of the completion.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Absolute continuity of measures](../../../MeasureTheory/absolute-continuity-densities/absolute-continuity-of-measures/domination-of-null-sets.md)
- [Closability and closure of a semibounded quadratic form](../../operator-theory/spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/closure-of-a-semibounded-form.md)

## Proof depends on

- [Unique bounded extension of a bounded linear map from a dense subspace](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md)

## Expansion

Distinguish the abstract completion from its image in $H$. Identify
all limits of sequences tending to zero in the ambient norm before
considering the domain of the closed form.

## Related topics

- [Failure of closability for squared point evaluation](../../operator-theory/spectral-theory/partial-hilbert-operators/nonclosability-of-a-point-evaluation-form/failure-of-closability-for-squared-point-evaluation.md) treats a single point mass.

## Sources

The kernel, the closability criterion for these measures and the
formula for the closed form are derived here.
