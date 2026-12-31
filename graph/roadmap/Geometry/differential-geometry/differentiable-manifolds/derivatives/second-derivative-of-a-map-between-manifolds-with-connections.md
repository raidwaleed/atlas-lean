# Second derivative of a map between manifolds with affine connections

Let $M$ and $N$ be smooth real manifolds without boundary, of finite dimensions $m$ and $n$. Let $\nabla^M$ and $\nabla^N$ be smooth affine connections on them, that is, [covariant derivatives](../vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md) on the tangent bundles whose coefficients in every smooth chart are smooth functions. No metric is given, and the torsion may be nonzero. In a chart $(x^1, \dots, x^m)$ of $M$ and a chart $(y^1, \dots, y^n)$ of $N$ the coefficients are defined by

$$\nabla^M_{\partial_i} \partial_j = \sum_{k=1}^m \Gamma^k_{ij} \, \partial_k, \qquad \nabla^N_{\partial_a} \partial_b = \sum_{c=1}^n \widetilde\Gamma^c_{ab} \, \partial_c,$$

so the first lower index is the direction of differentiation.

Let $f\colon M \to N$ be a map of class $C^2$ and $p \in M$. The *second derivative* of $f$ at $p$, also called the *second fundamental form* of $f$ at $p$, is the bilinear map

$$\nabla df_p\colon T_pM \times T_pM \to T_{f(p)}N$$

that is given, in any chart of $M$ around $p$ and any chart of $N$ around $f(p)$, by

$$\nabla df_p(u, v) = \sum_{c=1}^n \sum_{i,j=1}^m \Bigl( \frac{\partial^2 f^c}{\partial x^i \partial x^j}(p) - \sum_{k=1}^m \Gamma^k_{ij}(p) \frac{\partial f^c}{\partial x^k}(p) + \sum_{a,b=1}^n \widetilde\Gamma^c_{ab}(f(p)) \frac{\partial f^a}{\partial x^i}(p) \frac{\partial f^b}{\partial x^j}(p) \Bigr) u^i v^j \, \partial_c,$$

where $f^c = y^c \circ f$, $u = \sum_i u^i \partial_i$ and $v = \sum_j v^j \partial_j$. The vector on the right does not depend on the two charts.

In particular, $\nabla df_p$ is symmetric when both connections are torsion-free, because then $\Gamma^k_{ij} = \Gamma^k_{ji}$ and $\widetilde\Gamma^c_{ab} = \widetilde\Gamma^c_{ba}$.

## Remarks

For a function $f\colon M \to \mathbb{R}$ of class $C^2$ on a Riemannian manifold, with the Levi-Civita connection on $M$ and the usual derivative on $\mathbb{R}$, this is the [covariant Hessian](../riemannian-geometry/riemannian-gradient-and-hessian/hessian.md) of $f$.

## Expansion

Take a curve $\gamma$ in $M$ with velocity $u$ at the time $0$, and a vector field $V$ of class $C^1$ near $p$ with $V(p) = v$. The vectors $df(V(\gamma(t)))$ form a vector field along the curve $f \circ \gamma$. Its covariant derivative at the time $0$, minus $df_p(\nabla^M_u V)$, is a vector that is defined without charts; in charts the derivatives of the components of $V$ cancel, and the formula of the statement remains. This is the idea of the proof that the charts do not matter, and it is not part of the statement.

- Source-check: look in Eells and Lemaire's report for the second fundamental form of a map between Riemannian manifolds, compare the statement with it and give the place. The statement here allows any smooth affine connections.

## Depends on

- [Covariant derivative on a vector bundle](../vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)
- [The derivative of a map at a point](derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [The pointwise torsion tensor](../vector-bundles/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-tensor.md)

## Proof depends on

None.

## Sources

- J. Eells and L. Lemaire, "A report on harmonic maps", *Bulletin of the London Mathematical Society* 10 (1978), 1–68 (not read; unverified).
