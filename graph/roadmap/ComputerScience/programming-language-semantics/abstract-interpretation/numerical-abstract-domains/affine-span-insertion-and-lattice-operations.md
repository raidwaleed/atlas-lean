# Affine span and the lattice operations in Karr's domain

Let $K$ be a field, for example $\mathbb Q$, and $n$ a nonnegative integer. Use the [affine subspace description](karr-domain-and-affine-subspaces.md) of [Karr's domain](karr-affine-equality-abstract-domain.md), with the empty subspace included. Take the complete lattices of subsets and of affine subspaces of $K^n$, each ordered by inclusion.

Abstraction takes a subset $S$ of $K^n$ to its affine span $\operatorname{aff}(S)$, the least affine subspace containing it. Concretization takes an affine subspace $V$ to its underlying set $\gamma(V)$. These maps form a Galois insertion: for every such $S$ and $V$,

$$
\operatorname{aff}(S)\le V\quad\Longleftrightarrow\quad S\subseteq\gamma(V),
\qquad \operatorname{aff}(\gamma(V))=V.
$$

The span of the empty set is the empty subspace. For any two affine subspaces $U,V$, the meet and join satisfy

$$
\gamma(U\wedge V)=\gamma(U)\cap\gamma(V),\qquad
U\vee V=\operatorname{aff}\bigl(\gamma(U)\cup\gamma(V)\bigr).
$$

## Remarks

The following way to compute the intersection is separate from the insertion and lattice identities. Stack the equations for the two solution sets and row-reduce the augmented matrix. In reduced row echelon form, a pivot in the last column is exactly the obstruction to a solution: its row reads $0=1$.

## Sources

- M. Karr, "Affine relationships among variables of a program", *Acta Informatica* 6(2):133–151, 1976, Sections 2–3, <https://doi.org/10.1007/BF00268497>
- M. Müller-Olm and H. Seidl, "A note on Karr's algorithm", *ICALP 2004*, LNCS 3142, Springer, 2004, pp. 1016–1028, Section 2, <https://doi.org/10.1007/978-3-540-27836-8_85>
