# A group of order p² is isomorphic to $C_p \times C_p$ or to $C_{p^2}$

Let $C_n$ denote a cyclic group of order $n$. Let $p$ be a prime and let $G$ be a group of order $p^2$. Then $G$ is isomorphic to the direct product $C_p \times C_p$ or to $C_{p^2}$.

## Proof sketch

The proof uses:

- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the possible element orders $1$, $p$ and $p^2$
- [A homomorphism from a group is injective if and only if its kernel is trivial](../../group-basics/homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md), applied in the noncyclic case to $(i,j)\mapsto a^i b^j$ from $C_p\times C_p$ to $G$, where $a$ is a nonidentity central element and $b\notin\langle a\rangle$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 4.18, p. 63, and p. 13 for the notation $C_n$.
- Keith Conrad, *Conjugation in a group*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf> (copy read 10 December 2026), Corollary 6.11, p. 14.
