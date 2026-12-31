# Regular Weyl weight of the equal-block coordinate Levis

Let $F$ be a number field, $m,\ell$ positive integers and $n=m\ell$. In $G=\mathrm{GL}_n(F)$ let $\mathcal L_{m,\ell}$ consist of the distinct subgroups $M$ that act by arbitrary invertible maps on each of $\ell$ coordinate subspaces of dimension $m$ in a direct sum decomposition of $F^n$. Thus the blocks are unordered and need not consist of consecutive coordinates. Count subgroups, not conjugacy classes.

Write $W_0^G$ for the group of all coordinate permutations and $W_0^M$ for its subgroup preserving each block individually. Let $s$ range over permutations of the blocks themselves. They act by permuting coordinates on $U=\mathbb R^\ell/\mathbb R(1,\ldots,1)$. Put $D(s)=|\det((s-I)|_U)|$, where $I$ is the identity. Call $s$ regular if $D(s)\ne 0$.

The count and the resulting sum of regular Weyl weights are

$$
|\mathcal L_{m,\ell}|=\frac{n!}{(m!)^\ell\ell!},\qquad
\sum_{M\in\mathcal L_{m,\ell}}\frac{|W_0^M|}{|W_0^G|}
\sum_{s\ \mathrm{regular}}\frac{1}{D(s)}=\frac{1}{\ell^2}.
$$

The weight omits all operator traces. For $\ell=1$ the determinant on the zero space is $1$.

## Depends on

- [Weyl determinant for a block Levi subgroup of GLₙ](../../langlands-l-functions-and-functoriality/block-levi-weyl-determinant.md), for the block permutation action and the split space modulo scalars

## Proof depends on

- [Weyl determinant for a block Levi subgroup of GLₙ](../../langlands-l-functions-and-functoriality/block-levi-weyl-determinant.md), for the regular permutations and the value of $D(s)$
- [Number of permutations of a finite type](../../../../Combinatorics/permutations/card-perm.md), for the coordinate and block orderings
- [Number of permutations with all cycles of length $r$](../../../../Combinatorics/stirling-bell-eulerian/eulerian-numbers/associated-stirling-eulerian-numbers/card-r-cycle-perm.md), with $r=\ell$ on $\ell$ objects when $\ell\ge 2$

## Expansion

Distinguish permutations inside the blocks from permutations of the blocks. Account for the ordering of the blocks when passing from lists of coordinates to subgroups, including when $m=1$.

## Sources

- The count and the sum of weights are derived here.
