# Lie–Kolchin theorem for connected soluble linear groups over an algebraically closed field

Let $k$ be an algebraically closed field of any characteristic and let $n \ge 1$ be an integer. The closed sets of the Zariski topology on $\mathrm{GL}_n(k)$ are the sets of common zeros in $\mathrm{GL}_n(k)$ of families of polynomials over $k$ in the $n^2$ matrix entries. Let $G$ be a subgroup of $\mathrm{GL}_n(k)$ that is [solvable](../../../../GroupTheory/soluble-finite-groups/solvable-group.md) as an abstract group and connected in the topology induced by the Zariski topology.

Then there is a matrix $x \in \mathrm{GL}_n(k)$ such that $x g x^{-1}$ is upper triangular for every $g \in G$. In particular, the elements of $G$ have a common eigenvector in $k^n$.

## Expansion

It is enough to find a common eigenvector of $G$; one then passes to the quotient of $k^n$ by the line that it spans. For this one replaces $k^n$ by a nonzero $G$-stable subspace $W$ of least dimension, on which $G$ acts irreducibly, and $G$ by its image in $\mathrm{GL}(W)$, which is again connected and solvable. If the image is trivial, every nonzero vector is a common eigenvector. Otherwise its commutator subgroup $H$ is connected and has smaller derived length, so by induction $H$ has a common eigenvector in $W$. The sum of the common eigenspaces of $H$ is stable under $G$, so it is $W$, and $H$ is diagonal in a suitable basis. The conjugates of an element of $H$ under $G$ are diagonal in this basis with the same eigenvalues, so they are finitely many, and since $G$ is connected there is only one. So $H$ commutes with $G$ and, by Schur's lemma, consists of scalars. These have determinant $1$, so $H$ is finite, and being connected it is trivial. Hence $G$ acts on $W$ by commuting operators, and these have a common eigenvector. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Humphreys's book and in Springer's book for the Lie–Kolchin theorem, compare the statement and the assumptions on the subgroup with them and give the places.

## Depends on

- [Solvable group](../../../../GroupTheory/soluble-finite-groups/solvable-group.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Common eigenvector of commuting endomorphisms](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/commuting-families-and-joint-eigenvectors/exists-common-eigenvector-of-commute.md)
- [Derived length of a solvable group](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/derived-length.md)
- [Surjective images of solvable groups are solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/surjective-images-of-solvable-groups-are-solvable.md)

## Sources

- J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer, 1975 (not read; unverified).
- T. A. Springer, *Linear Algebraic Groups*, second edition, Birkhäuser, 1998 (not read; unverified).
