# Families of sets of odd size with even pairwise intersections

Let $n \ge 0$ be an integer, let $X$ be a set with $n$ elements, and let $\mathcal{F}$ be a set of subsets of $X$, which may be empty. Suppose that $|A|$ is odd for every $A \in \mathcal{F}$, and that $|A \cap B|$ is even for all $A, B \in \mathcal{F}$ with $A \ne B$. Then

$$|\mathcal{F}| \le n.$$

## Expansion

Let $\mathbb{F}_2$ be the field with two elements, and assign to each $A \in \mathcal{F}$ its characteristic vector $u_A \in \mathbb{F}_2^X$. For the standard bilinear form, $u_A \cdot u_B$ is the residue of $|A \cap B|$ modulo $2$. So $u_A \cdot u_A = 1$, and $u_A \cdot u_B = 0$ for $A \ne B$. If a linear combination of the vectors $u_A$ is zero, then its product with $u_B$ is the coefficient of $u_B$, so all coefficients are zero. Therefore the vectors $u_A$ are linearly independent, and there are at most $n$ of them. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Berlekamp's article for the bound for sets of odd size with even intersections, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Unique finite coefficient expressions](../../../LinearAlgebra/bases-and-dimension/linear-independence/unique-finite-coefficient-expressions.md), for linear independence
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)

## Related topics

- [The Ray-Chaudhuri–Wilson bound for uniform families with few intersection sizes](ray-chaudhuri-wilson-bound.md)

## Sources

- E. R. Berlekamp, *On subsets with intersections of even cardinality*, Canadian Mathematical Bulletin 12 (1969), 471–474 (not read; unverified).
