# Kekulé structures and disjoint monotone path families of a benzenoid system

Use benzenoid systems $B$ drawn in the hexagonal lattice with vertical edges, their Kekulé structures, peaks, valleys and monotone paths as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Let $B$ have as many peaks as valleys, let $k$ be their common number, and let $P_1,\dots,P_k$ be the peaks and $V_1,\dots,V_k$ the valleys, each listed in an arbitrary order.

**Theorem.** The Kekulé structures of $B$ are in bijection with the families of $k$ pairwise vertex-disjoint monotone paths joining the $k$ peaks to the $k$ valleys. Such a family consists of a permutation $\sigma$ of $\{1,\dots,k\}$ and, for each $i$, a monotone path in $B$ from $P_i$ to $V_{\sigma(i)}$, where no two of the $k$ paths have a common vertex.

See [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md) for the number of these families as a determinant, and [A benzenoid system with unequal numbers of peaks and valleys has no Kekulé structure](benzenoids-with-unequal-numbers-of-peaks-and-valleys.md) for the case of unequal numbers.

## Proof sketch

Given a perfect matching $M$, start at each peak and walk downward along the unique matched slanted edge, then the unmatched vertical edge below, and so on; the walk alternates matched slanted edges and unmatched vertical edges and stops at a valley. These $k$ walks are vertex-disjoint monotone paths. Conversely, the matching is recovered by taking every slanted edge on the paths and every vertical edge off them.

## Sources

- Peter John and Horst Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, in *Advances in the Theory of Benzenoid Hydrocarbons*, Topics in Current Chemistry, vol. 153, Springer, 1990, pp. 145–179. <https://doi.org/10.1007/3-540-51505-4_22>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 14 (*Determinant Formulas*, pp. 245–272). <https://doi.org/10.1007/978-3-662-00892-8>
