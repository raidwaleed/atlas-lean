# John–Sachs determinant theorem for Kekulé counts of benzenoids

The number of Kekulé structures of a benzenoid system drawn with vertical edges, with as many peaks as valleys, is the absolute value of the determinant of the matrix that counts monotone downward paths from its peaks to its valleys.

Use benzenoid systems $B$ drawn in the hexagonal lattice with vertical edges, their Kekulé structures, $K(B)$, peaks, valleys and monotone paths as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Let $B$ have as many peaks as valleys, let $k$ be their common number, and let $P_1,\dots,P_k$ be the peaks and $V_1,\dots,V_k$ the valleys, each listed in an arbitrary order. Let $W$ be the $k\times k$ matrix whose entry $W_{ij}$ is the number of monotone paths in $B$ from $P_i$ to $V_j$.

**Theorem.**

$$K(B)=\lvert\det W\rvert.$$

See [A benzenoid system with unequal numbers of peaks and valleys has no Kekulé structure](benzenoids-with-unequal-numbers-of-peaks-and-valleys.md) for the other case, [Kekulé structures and disjoint monotone path families of a benzenoid system](kekule-structures-and-disjoint-monotone-path-families.md) for the bijection behind the formula, [Every benzenoid system has a peak and a valley](benzenoid-systems-have-a-peak-and-a-valley.md) for $k\ge1$, and [Peaks, valleys and Kekulé structures of benzene](peaks-valleys-and-kekule-structures-of-benzene.md) for the smallest example.

## Remarks

The source's claims beyond the statement above. Reordering the peaks or valleys permutes the rows or columns of $W$, changing at most the sign of its determinant. The theorem is standard in the Kekulé-structure literature since the work of John and Sachs. The determinant has size equal to the number of peaks, typically far smaller than the number of vertices, which makes it the method of choice for hand and machine counts of Kekulé structures of large benzenoid hydrocarbons.

## Proof sketch

By [Kekulé structures and disjoint monotone path families of a benzenoid system](kekule-structures-and-disjoint-monotone-path-families.md), $K(B)$ is the number of families of $k$ pairwise vertex-disjoint monotone paths joining the $k$ peaks to the $k$ valleys. The Lindström–Gessel–Viennot argument, applied to the acyclic network of downward edges with the $y$-coordinate as rank, expresses the signed count of these families as $\det W$: a family in which the path from $P_i$ ends at $V_{\sigma(i)}$ counts with the sign of the permutation $\sigma$, and the families with two paths that meet cancel in pairs when the two paths exchange their parts after a common vertex. When the peaks and the valleys are listed in the planar boundary order, the vertex-disjoint families have a common sign, and another order multiplies all signs by the same factor. So with arbitrary row and column orders the number of families is $\lvert\det W\rvert$.

This is the argument of the [Lindström–Gessel–Viennot lemma](../../../Combinatorics/catalan-numbers-lattice-paths/dyck-paths-lattice-walks/lindstrom-gessel-viennot.md). That page states the case in which two paths that join the listed vertices in crossing order always meet; the signed form used here does not need this condition.

## Sources

- Peter John and Horst Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, in *Advances in the Theory of Benzenoid Hydrocarbons*, Topics in Current Chemistry, vol. 153, Springer, 1990, pp. 145–179. <https://doi.org/10.1007/3-540-51505-4_22>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 14 (*Determinant Formulas*, pp. 245–272). <https://doi.org/10.1007/978-3-662-00892-8>
