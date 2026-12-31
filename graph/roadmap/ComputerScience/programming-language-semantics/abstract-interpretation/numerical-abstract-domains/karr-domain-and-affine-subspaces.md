# Karr's domain and affine subspaces over a field

Let $K$ be a field and $n$ a nonnegative integer. A subset of $K^n$ belongs to the [Karr affine-equality domain](karr-affine-equality-abstract-domain.md) if and only if it is the underlying set of an affine subspace of $K^n$. Here the empty set counts as an affine subspace; a nonempty one is a translate of a linear subspace.

## Proof sketch

The empty set belongs to both families. If $p$ solves $Ax=b$, the solutions are precisely the translates by $p$ of vectors in the kernel of $A$.

Conversely, take a point $p$ of a nonempty affine subspace with direction $D$. A vector belongs to the subspace just when it has the same image as $p$ in $K^n/D$. Writing this quotient map in coordinates gives the required system, with no equations when $D=K^n$.

See also [affine span and the lattice operations](affine-span-insertion-and-lattice-operations.md).

## Sources

- M. Karr, "Affine relationships among variables of a program", *Acta Informatica* 6(2):133–151, 1976, Sections 2–3, <https://doi.org/10.1007/BF00268497>
- M. Müller-Olm and H. Seidl, "A note on Karr's algorithm", *ICALP 2004*, LNCS 3142, Springer, 2004, pp. 1016–1028, Section 2, <https://doi.org/10.1007/978-3-540-27836-8_85>
