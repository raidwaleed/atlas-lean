# Shifting a regular billiard chain by a time between collisions

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $B_t$, for $t \in \mathbb{R}$, be the [billiard maps](billiard-maps-of-a-triangle.md) of $Q$.

**Theorem.** Let $(z, d) \in \mathbb{C} \times S^1$ have a [regular chain](billiard-chain-in-a-triangle.md) $(t_n, p_n, j_n, d_n)_{n \in \mathbb{Z}}$,
let $t \in \mathbb{R}$ with $t \ne t_n$ for every $n$, and let $k \in \mathbb{Z}$ be the unique index with $t_k < t < t_{k+1}$. Then

$$(t_{n+k} - t, \; p_{n+k}, \; j_{n+k}, \; d_{n+k})_{n \in \mathbb{Z}}$$

is a regular chain for $B_t(z, d) = (p_k + (t - t_k) d_k, \; d_k)$, and $B_s(B_t(z, d)) = B_{s+t}(z, d)$ for every $s \in \mathbb{R}$.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)
- [Billiard maps and phase measure of a triangle](billiard-maps-of-a-triangle.md)

## Proof depends on

- [A phase point has at most one regular billiard chain](uniqueness-of-regular-chains.md), so that the shifted chain is the one that
  defines the maps at $B_t(z, d)$

## Expansion

A good expansion checks the argument in the commit message: the shifted sequence satisfies each condition of a regular chain for
$B_t(z, d)$, and the uniqueness of regular chains makes it the chain that defines $B_s$ at that point.

## Sources

The result is derived here. The proof is in the commit message.
