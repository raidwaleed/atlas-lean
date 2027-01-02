# Multiplicative height in homogeneous coordinates

Let $K$ be a field with a finite multiset of real-valued absolute values and a set of nonarchimedean real-valued absolute values. Each nonzero element has value one at all but finitely many members of the latter set, and the product of all its values is one, counting the multiset with multiplicity. For a finite coordinate set $I$ and a projective point represented by a nonzero tuple $(x_i)_{i\in I}$ over $K$, its multiplicative height is the product, over the absolute values $v$ in both families, of $\max_{i\in I}v(x_i)$, counting multiplicities. Coordinates are considered up to a common nonzero scalar; a representative cannot exist when $I$ is empty.

## Idea

Changing representatives multiplies each local maximum by the absolute value of the same scalar. Those local factors multiply to one, which explains why no choice of scale appears in the height.

## Statements

- [Height of a point represented by a nonzero tuple](height-of-a-point-represented-by-a-nonzero-tuple.md) — `Projectivization.mulHeight`.

## In Mathlib

- [`Height.mulHeight_smul_eq_mulHeight`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Height/Basic.lean#L335 "Height.mulHeight_smul_eq_mulHeight") — invariance of tuple height under nonzero scaling.
- [`Height.mulHeight_eval_le`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Height/MvPolynomial.lean#L303 "Height.mulHeight_eval_le") — an upper bound after evaluation of homogeneous polynomials.
