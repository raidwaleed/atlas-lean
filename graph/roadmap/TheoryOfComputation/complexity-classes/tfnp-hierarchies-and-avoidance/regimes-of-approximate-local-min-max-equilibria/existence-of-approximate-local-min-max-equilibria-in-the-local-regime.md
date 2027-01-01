# Existence of approximate local min-max equilibria on nonempty polytopes in the local regime

Let $K$ be the set of the points $(x,y)\in[0,1]^{d_1}\times[0,1]^{d_2}$ that satisfy finitely many affine inequalities $g_j(x,y)\le0$, and let $K$ be nonempty. Let $f$ be a real function on $[0,1]^{d_1}\times[0,1]^{d_2}$ that is differentiable there, at boundary points relative to the cube, and whose gradient is $L$-Lipschitz, $L>0$. If $\varepsilon>0$ and $0<\delta<\sqrt{2\varepsilon/L}$, then there is an [$(\varepsilon,\delta)$-local min-max equilibrium](../continuous-local-search-and-gradient-descent/approximate-local-min-max-equilibrium.md).

## Proof sketch

Derived here. Write $\Pi_K$ for the Euclidean projection onto $K$. $K$ is nonempty, compact and convex, so the continuous map $F(x,y)=\Pi_K(x-\nabla_xf(x,y),\,y+\nabla_yf(x,y))$ from $K$ to $K$ has a fixed point $(x^*,y^*)$ by Brouwer. The projection inequality at $(x^*,y^*)$ gives $\langle\nabla_xf(x^*,y^*),x-x^*\rangle\ge0$ for all feasible $(x,y^*)$ and $\langle\nabla_yf(x^*,y^*),y-y^*\rangle\le0$ for all feasible $(x^*,y)$. Since the gradient is $L$-Lipschitz, $f(x,y^*)\ge f(x^*,y^*)-\frac L2\|x-x^*\|^2>f(x^*,y^*)-\varepsilon$ if $\|x-x^*\|\le\delta$, and $f(x^*,y) < f(x^*,y^*)+\varepsilon$ if $\|y-y^*\|\le\delta$ in the same way.

## Depends on

- [Approximate local min-max equilibria over a polytope](../continuous-local-search-and-gradient-descent/approximate-local-min-max-equilibrium.md)

## Proof depends on

- [Brouwer Convex](../../../../Topology/not-yet-classified/brouwer-fixed-point-of-is-compact-convex.md)

## Expansion

- Compare with the source: the bound on $\delta$, and whether it states that the feasible set is nonempty. That condition is added here.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623 (not read; unverified).
