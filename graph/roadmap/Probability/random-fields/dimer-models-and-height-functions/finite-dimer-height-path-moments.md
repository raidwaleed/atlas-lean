# Finite path formula for mixed centered domino heights

Let $P$ be a finite nonempty simply connected polyomino with a domino tiling.
Color its squares white and black. Give each pair $e=(w,b)$ of adjacent
squares a positive weight $a_e$, and choose a tiling $M$ with probability
proportional to the product of its domino weights. Normalize the integer
height $h_M$ to zero at a fixed boundary corner and put
$h^0(x)=h_M(x)-\mathbb E[h_M(x)]$ at every corner $x$.

Let $K$ be a complex Kasteleyn matrix with rows indexed by the white squares
and columns by the black squares, zero off adjacencies, with
$|K(w,b)|=a_e$ on each adjacency. Assume all nonzero terms of its
Leibniz determinant expansion, including permutation signs, have the
same phase. The two color classes have equal size, and the tiling gives
a nonzero term, so $C=K^{-1}$ exists.

Fix $k\ge 1$ pairwise edge-disjoint paths of lattice sides in $P$, directed
from corners $u_i$ to corners $v_i$ for $1\le i\le k$. Write $T_i$ for
the steps of path $i$ that separate two squares. For such a step $s$ let
$e(s)$ join those squares and put $\sigma(s)=1$ if the white square is
on the left, $-1$ if the black square is on the left.

For a choice $s_i\in T_i$ write $e(s_i)=(w_i,b_i)$ and form the matrix

$$
D_{ij}=\begin{cases}
0 & i=j,\\
K(w_i,b_i)C(b_i,w_j) & i\ne j.
\end{cases}
$$

Then

$$
\mathbb E\!\left[\prod_{i=1}^k\bigl(h^0(v_i)-h^0(u_i)\bigr)\right]
=4^k\!\sum_{(s_1,\ldots,s_k)\in T_1\times\cdots\times T_k}
\left(\prod_{i=1}^k\sigma(s_i)\right)\det D.
$$

The sum is zero if any $T_i$ is empty. Steps whose domino edges share a
square are included: their joint inclusion probability vanishes, but
their centered correlation need not. If all $u_i$ lie on the boundary,
the left side is the mixed moment of the centered heights at the $v_i$.

## Depends on

- [Weighted dimer configurations](dimer-configuration-and-partition-function.md) for the probability on tilings.
- [Bipartite Kasteleyn matrix](kasteleyn-orientation-and-matrix.md) for the white-to-black matrix of edge weights and phases.
- [Thurston height function](thurston-dimer-height-function.md) for the integer increments and deterministic boundary heights.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) for the signed terms in the phase hypothesis.

## Proof depends on

- [Kenyon's determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md) for the edge inclusion minors.
- [Determinant of a matrix product](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-mul.md) for the inclusion formula under the common-phase hypothesis.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) for the expansion in principal minors.

## Sources

The finite identity under the stated phase hypothesis is derived here
from the height convention and the edge inclusion formula. The path
method is credited to R. Kenyon, *Conformal invariance of domino tiling*,
Ann. Probab. 28 (2000), §6 (not read; unverified). No scaling limit is
assumed.
