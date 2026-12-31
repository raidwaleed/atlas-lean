# Constant rank theorem for smooth maps between manifolds

Let $M$ and $N$ be smooth real manifolds without boundary, of finite dimensions $m$ and $n$, and let $f\colon M \to N$ be a smooth map. Let $p \in M$ and let $r \ge 0$ be an integer such that the [differential](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md) $df_q\colon T_qM \to T_{f(q)}N$ has rank $r$ for every $q$ in some neighbourhood of $p$.

Then there are a smooth chart $\varphi\colon U \to \mathbb{R}^m$ of $M$ with $p \in U$ and $\varphi(p) = 0$, and a smooth chart $\psi\colon V \to \mathbb{R}^n$ of $N$ with $\psi(f(p)) = 0$ and $f(U) \subseteq V$, such that

$$\psi\bigl(f(\varphi^{-1}(x_1, \dots, x_m))\bigr) = (x_1, \dots, x_r, 0, \dots, 0) \qquad \text{for every } (x_1, \dots, x_m) \in \varphi(U).$$

Here a smooth chart is a diffeomorphism from an open subset of the manifold onto an open subset of $\mathbb{R}^m$, or of $\mathbb{R}^n$.

## Remarks

The [constant rank theorem](../../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md) between $\mathbb{R}^d$ and $\mathbb{R}^m$ states the case of open subsets of Euclidean spaces, also for maps of class $C^k$ with $k \ge 1$ finite and for analytic maps.

## Expansion

Read $f$ in a chart around $p$ and a chart around $f(p)$. The map between open subsets of Euclidean spaces that results has constant rank $r$ near the image of $p$, so the theorem for Euclidean spaces applies to it. Compose the charts that it gives with the two charts of the manifolds. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lee's book for the rank theorem, compare the statement with it and give the place.

## Depends on

- [Smooth manifolds and the order of differentiability](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Maximal atlas of a manifold](../../smooth-structures/smooth-manifold/maximal-atlas-of-a-manifold.md)
- [The derivative of a map at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)

## Proof depends on

- [Constant rank theorem](../../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md)
- [Chain rule for the derivative](../../derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)

## Sources

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218, Springer, 2013 (not read; unverified).
