# Extension of scalars in the cyclic complexes

Let $k\to k'$ be a homomorphism of commutative rings and $(C,b,B)$ a mixed complex over $k$. Then $C'=C\otimes_kk'$ is a mixed complex over $k'$, and there are natural maps of complexes of $k'$-modules

$$
CC(C)\otimes_kk'\to CC(C'),\qquad CC^-(C)\otimes_kk'\to CC^-(C'),\qquad CP(C)\otimes_kk'\to CP(C')
$$

that commute with $u$ and with the maps between the three complexes, where $CC$, $CC^-$ and $CP$ are the [cyclic, negative cyclic and periodic cyclic complexes](cyclic-negative-and-periodic-complexes.md).

1. The first map is always an isomorphism. If $k'$ is flat over $k$, then $HC_n(C)\otimes_kk'\cong HC_n(C')$ for all $n$.
2. The second and the third map are isomorphisms if $k'$ is a finitely generated projective $k$-module, and also if there is an $m$ with $C_n=0$ for all $n>m$. In the first case $HC^-_n(C)\otimes_kk'\cong HC^-_n(C')$ and $HP_n(C)\otimes_kk'\cong HP_n(C')$ for all $n$; in the second case this holds if $k'$ is flat over $k$.
3. For a flat extension alone this fails. Let $k\ne0$, $k'=k[t]$, $C_n=k$ for all even $n\ge0$ and $C_n=0$ otherwise, with $b=B=0$. Then the map $HC^-_0(C)\otimes_kk[t]\to HC^-_0(C')$ is not surjective.

## Depends on

- [Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex](cyclic-negative-and-periodic-complexes.md)

## Proof depends on

- [Tensoring distributes over an indexed direct sum](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md), for $CC(C)$ and for finite products
- [Tensoring with a flat module preserves exactness](../../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), for the homology
- The tensor product commutes with filtered colimits, here with the union of the submodules of $CP_n(C)$ of the families that start at a given power of $u$
- A finitely generated projective module is a direct summand of a free module of finite rank, for the comparison with infinite products

## Expansion

The proof compares the tensor product with infinite products of modules. An expansion has a page for this comparison.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5), for the negative and the periodic theory, as background (not read; unverified).

The statement and its proof are derived here.
