# Projective module of the tangent bundle of the real two-sphere

Let

$$A = \mathbb{R}[x, y, z] / (x^2 + y^2 + z^2 - 1),$$

and let $T$ be the $A$-module

$$T = \{(f, g, h) \in A^3 : xf + yg + zh = 0\}.$$

At a point $p$ of the unit sphere $S^2 \subset \mathbb{R}^3$ the values of an element of $T$ form a vector orthogonal to $p$, so the elements of $T$ define tangent vector fields on $S^2$.

Then $T \oplus A \cong A^3$, so $T$ is a finitely generated [projective](../../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md) and [stably free](../../stably-free-modules/adding-a-finite-free-summand-to-obtain-a-free-mo.md) $A$-module, but $T$ is not [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md).

## Expansion

The row $(x, y, z)$ is unimodular over $A$, because $x \cdot x + y \cdot y + z \cdot z = 1$, and $T$ is the kernel of the linear map $A^3 \to A$ that it defines. Suppose that $T$ is free. Then there is an invertible $3 \times 3$ matrix over $A$ with first row $(x, y, z)$. Let $w$ be its second row, considered as a polynomial map from $S^2$ to $\mathbb{R}^3$. At every point $p$ of $S^2$ the matrix of the values is invertible with first row $p$, so $w(p)$ is not a multiple of $p$. So $p \mapsto w(p) - \langle w(p), p \rangle\, p$ is a continuous tangent vector field on $S^2$ without zeros. By the hairy ball theorem there is no such field. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Swan's article and in Lam's book for the example of the tangent bundle of the two-sphere, compare the statement with it and give the places.

## Depends on

- [Adding a finite free summand to obtain a free module](../../stably-free-modules/adding-a-finite-free-summand-to-obtain-a-free-mo.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Projectivity via a section of the canonical free cover](../../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- [Finitely generated module](../../finitely-generated-module.md)

## Proof depends on

- [Completion of unimodular rows over a commutative ring](completion-of-unimodular-rows.md)
- [Hairy ball theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/hairy-ball-even-sphere-ambient.md)

## Sources

- R. G. Swan, Vector bundles and projective modules, *Transactions of the American Mathematical Society* 105 (1962), 264–277 (not read; unverified).
- T. Y. Lam, *Serre's Problem on Projective Modules*, Springer Monographs in Mathematics, Springer, 2006 (not read; unverified).
