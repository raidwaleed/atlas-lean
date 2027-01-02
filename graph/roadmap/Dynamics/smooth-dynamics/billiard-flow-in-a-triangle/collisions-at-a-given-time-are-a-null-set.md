# Phase points of a triangle with a collision at a given time are a null set

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $\mu$ be its [phase measure](billiard-maps-of-a-triangle.md) on $\mathbb{C} \times S^1$.

**Theorem.** For each $t \in \mathbb{R}$, the set of the points $(z, d) \in \mathbb{C} \times S^1$ that have a
[regular chain](billiard-chain-in-a-triangle.md) with $t$ among its collision times is $\mu$-null: it is contained in a Borel set of
$\mu$-measure $0$.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)
- [Billiard maps and phase measure of a triangle](billiard-maps-of-a-triangle.md)

## Proof depends on

- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md), for the collision point at time $t$ as the image of
  $z + t d$ under a product of reflections in the lines that contain the sides
- [Product measure by horizontal sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md),
  for the measure of a set whose section at each direction is a line

## Expansion

A good expansion checks the argument in the commit message: a collision at time $t$ puts $z + t d$ on the image of a side line under a
finite product of the three side reflections; these images are countably many lines; and for each such line $L$ the set of the
$(z, d)$ with $z + t d \in L$ is closed and $\mu$-null, since its section at each direction $d$ is a translate of $L$.

## Sources

The result is derived here. The proof is in the commit message.
