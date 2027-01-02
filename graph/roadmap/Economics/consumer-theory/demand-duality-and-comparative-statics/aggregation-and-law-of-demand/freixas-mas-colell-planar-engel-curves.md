# Freixas-Mas-Colell planar Engel curve weak axiom

In the common-demand aggregation setting of
[the local Jacobian criterion](aggregate-demand-local-weak-axiom-criterion.md),
assume $v^{\top}S(p,m^h)v<0$ for all $p\in\mathbb R^n_{++}$, all $h$, and
all $v$ not proportional to $p$.

Suppose that at each price $p$ the Engel curve lies in a plane through the
origin and is parametrized as

$$
f(p,m)=m\,e_1+\beta(m)\,e_2,\qquad p\cdot e_1=1,\quad p\cdot e_2=0,
$$

where $\beta\colon I\to\mathbb R$ is $C^1$. If $\beta'(m)$ and
$\beta(m)/m$ are both nondecreasing or both nonincreasing on $I$ (in
particular, if $I=(0,c)$ with $\lim_{m\downarrow 0}\beta(m)=0$ and $\beta$
is convex or concave), then for every price-independent income distribution
$m^1,\dots,m^H\in I$ aggregate demand $F(p)=\sum_h f(p,m^h)$ satisfies the
weak axiom at fixed total income.

Indeed, for $v\cdot F(p)=0$ the income-effect sum is
$(v\cdot e_2)^2\sum_h \beta'(m^h)(\beta(m^h)-\lambda m^h)$ with
$\lambda=\sum_h \beta(m^h)/M$. Since $\sum_h m^h(\beta(m^h)/m^h-\lambda)=0$,
the weighted Chebyshev sum inequality makes this sum nonnegative whenever
$\beta'(m)$ and $\beta(m)/m$ are comonotone, so the
[local Jacobian criterion](aggregate-demand-local-weak-axiom-criterion.md)
yields the weak axiom.

The affine and increasing-spread cases are stated separately in
[aggregate weak axiom for affine Engel curves and increasing spread](aggregate-warp-affine-and-increasing-spread.md).
The source's converse half of the characterization for planar Engel curves
with uniform curvature remains to be checked and formalized.

## Depends on

- [Local Jacobian criterion for the aggregate weak axiom](aggregate-demand-local-weak-axiom-criterion.md)
- [Aggregate weak axiom for affine Engel curves and increasing spread](aggregate-warp-affine-and-increasing-spread.md)
- [Rank of a demand system](demand-system-rank.md)

## Proof depends on

- [Local Jacobian criterion for the aggregate weak axiom](aggregate-demand-local-weak-axiom-criterion.md)

## Sources

- [Freixas and Mas-Colell (1987), Engel curves leading to the weak axiom in the aggregate, Econometrica 55](https://doi.org/10.2307/1913598):
  abstract, for the class of planar Engel curves with uniform curvature.
- The Chebyshev sufficient-condition derivation presented here is derived here.
