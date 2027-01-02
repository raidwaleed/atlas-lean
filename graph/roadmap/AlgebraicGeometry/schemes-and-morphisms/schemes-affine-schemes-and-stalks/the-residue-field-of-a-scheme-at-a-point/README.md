# The residue field of a scheme at a point

For a point $x$ on a scheme $X$, let $\mathcal O_{X,x}$ be the local ring of germs of functions at $x$. The residue field at $x$ is this ring modulo its unique maximal ideal.

## Idea

Germs keep the full local behaviour of functions. Passing to the residue field discards exactly the germs that vanish at the point.

## Statements

- [The residue field of a scheme at a point](statement.md) — `AlgebraicGeometry.Scheme.residueField`.

## In Mathlib

- [The spectrum of the local ring at a point maps back to the scheme](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/Stalk.lean#L66 "AlgebraicGeometry.Scheme.fromSpecStalk")
