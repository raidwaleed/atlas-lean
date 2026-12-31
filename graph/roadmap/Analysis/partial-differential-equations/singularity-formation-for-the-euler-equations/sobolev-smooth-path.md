# Paths of functions with square integrable derivatives of all orders

Let $I\subseteq\mathbb R$ be an interval and $k\ge1$. A **Sobolev-smooth path** on $I$ is a function $v\colon\mathbb R^3\times I\to\mathbb R^k$ such that for every $t\in I$ the function $v(\cdot,t)$ is smooth and all its derivatives $D_x^mv(\cdot,t)$, $m\ge0$, are in $L^2(\mathbb R^3)$, and such that for every $m\ge0$ the map $I\to L^2(\mathbb R^3)$, $t\mapsto D_x^mv(\cdot,t)$, is continuous.

Here smooth means infinitely differentiable. The derivative $D_x^mv(x,t)$ is the $m$-th Fréchet derivative of $y\mapsto v(y,t)$ at $x$, an $m$-linear map from $(\mathbb R^3)^m$ to $\mathbb R^k$, and $D_x^0v=v$. Its norm $|D_x^mv(x,t)|$ is the operator norm for the Euclidean norms. The space $L^2(\mathbb R^3)$ is taken for Lebesgue measure and for functions with values in these multilinear maps, so the last condition says that for all $m\ge0$ and $t\in I$

$$
\int_{\mathbb R^3}|D_x^mv(x,s)-D_x^mv(x,t)|^2\,dx\longrightarrow0\qquad\text{as }s\to t\text{ in }I.
$$

The interval may contain its endpoints or not, and it may be unbounded. If it is a single point, the last condition always holds. Nothing is assumed about derivatives in $t$.

## Depends on

- [The successive derivative criterion](../../calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md), for smooth functions on $\mathbb R^3$ and their derivatives of all orders
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for $L^2(\mathbb R^3)$
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md), for continuity in time

## Proof depends on

None.

## Related topics

Two assertions about these paths have pages of their own:

1. [Derivatives of a Sobolev-smooth path are bounded and jointly continuous](derivatives-of-a-sobolev-smooth-path-are-bounded-and-jointly-continuous.md)
2. [Products of Sobolev-smooth paths](products-of-sobolev-smooth-paths.md)

A related notion is [Class `C((0, T); H^k(U))`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-csobolev.md): real-valued functions, a single Sobolev order and a closed time interval, with weak derivatives.

## Sources

- The notion is defined here.
