# A flow that does not decrease an infinite measure has no compact set that absorbs every orbit

Let $d\ge1$ and let $V:\mathbb R^d\to\mathbb R^d$ be a continuously differentiable vector field whose integral curves are defined for all times, with the flow $(\varphi_t)_{t\in\mathbb R}$. Let $\rho:\mathbb R^d\to(0,\infty)$ be continuously differentiable with

$$
\operatorname{div}(\rho V)\ge0\qquad\text{on }\mathbb R^d,
$$

and let $\nu(U)=\int_U\rho(y)\,dy$ for Borel sets $U\subseteq\mathbb R^d$.

1. For every compact set $S\subset\mathbb R^d$ and every $t\ge0$ one has $\nu(\varphi_t(S))\ge\nu(S)$.
2. For every compact set $K\subset\mathbb R^d$ let $E_K$ be the set of the points $y$ for which there is a $T\ge0$ with $\varphi_t(y)\in K$ for all $t\ge T$. Then $\nu(E_K)\le\nu(K)<\infty$.

So if $\nu(\mathbb R^d)=\infty$, then for every compact set $K$ the points whose orbits do not stay in $K$ for all large times form a set of infinite measure. In particular no compact set contains every orbit from some time on.

## Depends on

None.

## Proof depends on

- [Continuous dependence on initial data for a `C¹` field](dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md)
- [Differentiability in the initial point](dependence-on-initial-data/has-fderiv-at-solutions-initial.md), for the derivative of $\varphi_t$
- [The derivative solves the variational equation](dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Liouville's formula for the principal matrix solution](linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Change of variables on an injective differentiable image](../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Continuity from below for increasing families of sets](../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md), for the two increasing unions in item 2

## Related results

- [Divergence Free Flow](measure-preserving-of-trace-fderiv-eq-ze.md), for $\rho=1$ and divergence zero, where the measure is preserved

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
