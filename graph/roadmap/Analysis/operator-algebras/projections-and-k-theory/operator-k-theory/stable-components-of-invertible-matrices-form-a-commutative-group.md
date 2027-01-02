# Stable path classes of invertible matrices form a commutative group

Let $C$ be a unital complex C-star algebra, and use the notation of [Stable invertible matrices and finite-stage paths](stable-path-relation-on-invertible-matrices.md).

1. Stable path-equivalence is an equivalence relation on $\mathrm{GL}_\infty(C)$, $\mathrm{GL}_\infty(C)_0$ is a normal subgroup, and the equivalence classes are its
   cosets.
2. The quotient group $\mathrm{GL}_\infty(C) / \mathrm{GL}_\infty(C)_0$ is commutative.
3. For $u \in \mathrm{GL}_n(C)$ and $v \in \mathrm{GL}_m(C)$ the product of the classes of $u$ and $v$ is the class of the block sum
   $\operatorname{diag}(u, v) \in \mathrm{GL}_{n+m}(C)$.

## Expansion

- Settle the lemma page on invertible complex matrices linked under `## Proof depends on`, then formalize the statement.
- For equal-size $u, v$, let $R(t)$ be the two-block rotation through $t$; $\operatorname{diag}(u, I)\,R(t)\,\operatorname{diag}(v, I)\,R(t)^{-1}$ joins $\operatorname{diag}(uv, I)$ to $\operatorname{diag}(u, v)$ as $t$ runs from $0$ to $\pi/2$.

## Depends on

- [Stable invertible matrices and finite-stage paths](stable-path-relation-on-invertible-matrices.md)

## Proof depends on

- [The invertible complex matrices of a fixed size form a path-connected set](invertible-complex-matrices-form-a-path-connected-group.md), for paths in $\mathrm{GL}_N(\mathbb C)$ from $1$ to permutation matrices.
- [Zero Extend Star Alg Hom](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom.md), for the zero padding $Z$ as a multiplicative linear map, so that $1+Z(u-1)$ is multiplicative and sends inverses to inverses.
- [Zero Extend Star Alg Hom isometry](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom-isometry.md), for continuity of the padding.
- [Reverse of a path](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/inverse-path.md), for symmetry of the relation.
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md), for the quotient by $\mathrm{GL}_\infty(C)_0$ and its cosets.
- Continuity of multiplication and of inversion on the invertible elements of a Banach algebra (plain text; Mathlib, `continuous_mul`, `NormedRing.inverse_continuousAt`), and concatenation of paths (plain text; Mathlib, `Path.trans`).
- The entrywise scalar map $M_N(\mathbb C)\to M_N(C)$, $\lambda\mapsto\lambda1$, is a unital multiplicative map, hence sends inverses to inverses, and it is continuous as a linear map from a finite-dimensional space (plain text; Mathlib, `Matrix.map_one`, `Matrix.map_mul`, `LinearMap.continuous_of_finiteDimensional`).
- Conjugation by a permutation matrix reindexes rows and columns simultaneously, and block matrices multiply blockwise (plain text; Mathlib, `Matrix.reindex`, `Matrix.fromBlocks_multiply`).

## Sources

- The proof is derived here. The identification of the product with the block sum is Proposition 8.1.3 of B. Blackadar, *K-Theory for Operator
  Algebras*, second edition, 1998 (not read; unverified).
