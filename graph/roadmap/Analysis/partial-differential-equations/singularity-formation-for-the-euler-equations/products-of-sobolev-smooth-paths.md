# Products of Sobolev-smooth paths

Let $I\subseteq\mathbb R$ be an interval and $k\ge1$. If $u\colon\mathbb R^3\times I\to\mathbb R$ and $v\colon\mathbb R^3\times I\to\mathbb R^k$ are [Sobolev-smooth paths](sobolev-smooth-path.md) on $I$, then the product $uv$, the function $(x,t)\mapsto u(x,t)\,v(x,t)$, is a Sobolev-smooth path on $I$.

In particular, if $v\colon\mathbb R^3\times I\to\mathbb R^3$ is a Sobolev-smooth path of vector fields on $\mathbb R^3$, then $D_xv\,v$ is a Sobolev-smooth path on $I$. Its value at $(x,t)$ is the derivative $D_xv(x,t)$ applied to the vector $v(x,t)$.

## Depends on

- [Paths of functions with square integrable derivatives of all orders](sobolev-smooth-path.md)
- [Spatial directional derivative of a time-dependent vector field](directional-deriv.md), for $D_xv\,v=(v\cdot\nabla_x)v$

## Proof depends on

- [Derivatives of a Sobolev-smooth path are bounded and jointly continuous](derivatives-of-a-sobolev-smooth-path-are-bounded-and-jointly-continuous.md)
- [Scalar multiplication of continuously differentiable maps on sets](../../calculus-in-normed-spaces/smooth-maps/scalar-multiplication-on-sets.md), for smoothness of the product
- [A binomial bound for a bilinear combination](../../calculus-in-normed-spaces/smooth-maps/bounds-on-higher-derivatives/a-binomial-bound-for-a-bilinear-combination.md), for the derivatives of the product
- [Hölder's inequality with an essentially bounded factor](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md), for $p=2$
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), for $p=2$

## Expansion

- Establish the statement in Lean or locate a settling source for it.

## Sources

- The statement and its proof are derived here.
