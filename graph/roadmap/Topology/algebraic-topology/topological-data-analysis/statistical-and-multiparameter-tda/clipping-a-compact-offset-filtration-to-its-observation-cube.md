# Clipping a compact offset filtration to its observation cube

Let $D\ge 1$ be an integer, let $Q\subset\mathbb R^D$ be a nonempty closed cube
and let $M\subseteq Q$ be compact. For each $r\ge 0$ put

$$
U_r=\bigcup_{a\in M}\{x\in\mathbb R^D:\|x-a\|_2\le r\},\qquad V_r=U_r\cap Q.
$$

Write $P_Q$ for nearest-point projection onto $Q$. The map

$$
H_r(s,x)=(1-s)x+sP_Q(x),\qquad 0\le s\le1,\quad x\in U_r,
$$

is a strong deformation retraction of $U_r$ onto $V_r$. It stays in $U_r$,
starts at the identity, ends in $V_r$ and fixes $V_r$ throughout. For
$r\le r'$ the inclusion $U_r\subseteq U_{r'}$ commutes with the homotopy at
every time. In particular, the retractions commute with the inclusions of the
clipped offsets $V_r\subseteq V_{r'}$. At $r=0$ the homotopy fixes all of $M$,
including points on the boundary of $Q$. For $M=\varnothing$ both offsets
are empty at every scale.

## Depends on

- [Compact subset](../../../compactness/compact-subsets/compact-subset.md)
- [Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Nearest-point projection onto a convex set](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)
- [Homotopy relative to a subspace](../../homotopy-theory/homotopy-relative-to-a-subspace.md)

## Proof depends on

- [The convex projection lies in the set](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-mem.md)
- [The convex projection fixes the points of the set](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-self-of-mem.md)
- [The convex projection is $1$-Lipschitz](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [Convexity of the norm](../../../../Analysis/banach-spaces/normed-spaces/convexity-of-the-norm/the-norm-is-convex-on-a-convex-set.md)

## Expansion

Check the homotopy on each closed ball and its compatibility with inclusions
of offsets at different radii.

## Sources

The simultaneous deformation retraction is derived here.
