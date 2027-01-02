# A benzenoid system with unequal numbers of peaks and valleys has no Kekulé structure

Use benzenoid systems $B$ drawn in the hexagonal lattice with vertical edges, their Kekulé structures, $K(B)$, peaks and valleys as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Let $p$ be the number of peaks and $v$ the number of valleys of $B$.

**Theorem.** If $p\ne v$ then $K(B)=0$.

See [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md) for the case $p=v$.

## Proof sketch

Colour the lattice properly black and white so that peaks are black (a peak has its neighbours below it, so all peaks lie in one colour class) and valleys are white. Every vertical edge of $B$ has one black and one white end, and a vertex of $B$ is an end of no vertical edge if it is a peak or a valley and of exactly one otherwise. So the numbers $n_{\mathrm b}$ and $n_{\mathrm w}$ of black and white vertices satisfy $n_{\mathrm b}-p=n_{\mathrm w}-v$, that is $n_{\mathrm b}-n_{\mathrm w}=p-v$. A perfect matching of a bipartite graph needs $n_{\mathrm b}=n_{\mathrm w}$.

## Sources

- Peter John and Horst Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, in *Advances in the Theory of Benzenoid Hydrocarbons*, Topics in Current Chemistry, vol. 153, Springer, 1990, pp. 145–179. <https://doi.org/10.1007/3-540-51505-4_22>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 14 (*Determinant Formulas*, pp. 245–272). <https://doi.org/10.1007/978-3-662-00892-8>
