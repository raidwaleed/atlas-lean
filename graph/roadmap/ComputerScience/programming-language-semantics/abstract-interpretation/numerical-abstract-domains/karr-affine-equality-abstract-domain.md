# Karr affine-equality abstract domain

Let $K$ be a commutative monoid under addition, with a multiplication that distributes on both sides over addition and for which zero is absorbing on both sides. Multiplication need not be associative or have an identity. Let $n$ be a nonnegative integer.

The *Karr domain* $\mathrm{Aff}(K^n)$ is a family of subsets of $K^n$. It contains the empty set and precisely the following nonempty sets: the solution sets

$$
\{x\in K^n\mid Ax=b\},\qquad
m\ge 0,\quad A\in K^{m\times n},\quad b\in K^m,
$$

where $m$ is an integer and the system has at least one solution. Here $(Ax)_i=\sum_{j=1}^n A_{ij}x_j$, with an empty sum equal to zero.

## Remarks

The following observations concern the inclusion order, not additional data in the definition. The empty set is bottom and the system with no equations gives the whole space as top. Even for $n=0$ these differ: the whole space contains the empty vector.

Over a field, see the [affine subspace characterization](karr-domain-and-affine-subspaces.md), the [affine span insertion and lattice operations](affine-span-insertion-and-lattice-operations.md), and the [canonical augmented matrix](canonical-augmented-matrix-of-an-affine-subspace.md).

## Sources

- M. Karr, "Affine relationships among variables of a program", *Acta Informatica* 6(2):133–151, 1976, Sections 2–3, <https://doi.org/10.1007/BF00268497>
- M. Müller-Olm and H. Seidl, "A note on Karr's algorithm", *ICALP 2004*, LNCS 3142, Springer, 2004, pp. 1016–1028, Section 2, <https://doi.org/10.1007/978-3-540-27836-8_85>
