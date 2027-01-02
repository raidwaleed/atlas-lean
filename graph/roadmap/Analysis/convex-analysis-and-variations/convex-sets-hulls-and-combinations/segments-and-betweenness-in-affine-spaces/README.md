# Segments and betweenness in affine spaces

Let $P$ be an affine space over a module for a partially ordered ring $R$. For points $x,y\in P$, their segment is the image of the parameter interval $0\le t\le1$ under the affine line map $t\mapsto x+t(y-x)$, with $y-x$ the displacement vector.

## Idea

Unlike a vector-space formula involving a sum of points, this parametrisation needs no origin: it starts at one endpoint and applies a scaled displacement.

## Statements

- [A segment in an affine space](a-segment-in-an-affine-space.md) (`affineSegment`)

## In Mathlib

- [`List.Wbtw`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Convex/BetweenList.lean#L39 "List.Wbtw") — Betweenness for an ordered list of points (`Mathlib/Analysis/Convex/BetweenList`).
- [`segment`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Convex/Segment.lean#L54 "segment") — Segments in modules as weighted sums of endpoints (`Mathlib/Analysis/Convex/Segment`).
