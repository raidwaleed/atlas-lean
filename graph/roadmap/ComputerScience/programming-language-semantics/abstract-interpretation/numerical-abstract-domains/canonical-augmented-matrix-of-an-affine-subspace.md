# Canonical augmented matrix of a nonempty affine subspace

Let $K$ be a field, $n$ a nonnegative integer and $V$ a nonempty affine subspace of $K^n$. Write $D$ for its direction, the linear subspace of differences of points of $V$, and let $r=\dim_K(K^n/D)$.

There is exactly one matrix $M=[A\mid b]$ over $K$, with $r$ rows, $n$ coefficient columns $A$ and one last column $b$, satisfying all four conditions:

1. $M$ is in reduced row echelon form.
2. The rank of $M$ is $r$.
3. No row has its first nonzero entry in the last column.
4. $V=\{x\in K^n\mid Ax=b\}$.

The case $r=0$ allows a matrix with no rows, including when $n=0$.

For the domain being represented, see [Karr's domain](karr-affine-equality-abstract-domain.md).

## Proof sketch

The proof uses [the description of affine subspaces by systems of equations](karr-domain-and-affine-subspaces.md), [existence of reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md) and [uniqueness within a row-equivalence class](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/is-reduced-row-echelon-unique-of-row-equ.md).

## Sources

- M. Karr, "Affine relationships among variables of a program", *Acta Informatica* 6(2):133–151, 1976, Sections 2–3, <https://doi.org/10.1007/BF00268497>
- M. Müller-Olm and H. Seidl, "A note on Karr's algorithm", *ICALP 2004*, LNCS 3142, Springer, 2004, pp. 1016–1028, Section 2, <https://doi.org/10.1007/978-3-540-27836-8_85>
