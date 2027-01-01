# Sign changes of dihedral angles at a vertex

Let $P, P' \subset \mathbb{R}^3$ be convex polytopes with nonempty interior and let $v \mapsto v'$ be a bijection between their vertex sets that induces a bijection between their faces of each dimension, preserving incidence. Let $v$ be a vertex of $P$ such that every face angle of $P$ at $v$ equals the corresponding face angle of $P'$ at $v'$. Label each edge $e$ of $P$ at $v$ with $+$ if its dihedral angle $\alpha_e$ is smaller than the dihedral angle $\alpha'_e$ of the corresponding edge of $P'$, with $-$ if it is larger, and with $0$ if they are equal. Going once around $v$ through the edges in their cyclic order on the boundary of $P$, ignoring those labelled $0$, let $m_v$ be the number of consecutive pairs (cyclically) with different signs. Then either every edge at $v$ is labelled $0$, or $m_v \ge 4$.

## Proof sketch

The proof uses:

- [Cauchy's arm lemma on the sphere](cauchy-arm-lemma.md): applied to the two arms of the vertex polygons cut off by a chord, or to the arm left when one side is removed.

## Remarks

The statement uses:

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md): the vertices, edges and two-dimensional faces of $P$ and $P'$ and their incidences.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Lemma 26.4 (Sign changes lemma) and its proof, stated within the proof of the Cauchy theorem; Theorem 26.8 and the remark after it observe that the argument uses only the face angles.
