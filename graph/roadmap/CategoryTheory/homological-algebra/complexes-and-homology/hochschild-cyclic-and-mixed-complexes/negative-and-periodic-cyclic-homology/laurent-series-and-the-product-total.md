# Laurent series and the product total of a mixed complex

Let $(C,b,B)$ be a mixed complex over a commutative ring $k$, and let $T(C)$ be its *product total*: $T_n(C)=\prod_{p\in\mathbb Z}C_{n+2p}$, with $(dx)_p=bx_p+Bx_{p-1}$. The [periodic cyclic complex](cyclic-negative-and-periodic-complexes.md) $CP(C)$ is the subcomplex of the families with $x_p=0$ for all sufficiently small $p$.

1. If there is an $m$ with $C_n=0$ for all $n<m$, then $CP(C)=T(C)$.
2. In general the two complexes have different homology. Let $k\ne0$, and for $i\in\mathbb Z$ let $C_{2i}$ be free with the basis element $x_i$ and $C_{2i+1}$ free with the basis element $y_i$. Let

    $$
    by_i=x_i,\qquad By_i=x_{i+1},\qquad bx_i=0,\qquad Bx_i=0 .
    $$

    This is a mixed complex with $HH_n(C)=0$ for all $n$, so $HP_n(C)=HC_n(C)=HC^-_n(C)=0$ for all $n$. But $H_n(T(C))\cong k$ for all odd $n$, and $H_n(T(C))=0$ for all even $n$.

So the product total is not invariant under quasi-isomorphisms of mixed complexes: the morphism $C\to0$ is an isomorphism on the homology for $b$, but not on that of the product totals.

## Depends on

- [Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex](cyclic-negative-and-periodic-complexes.md)

## Proof depends on

- [Cyclic theories are invariant under quasi-isomorphisms of mixed complexes](invariance-under-quasi-isomorphisms.md), for $HP(C)=0$ in item 2

## Expansion

In the example the differential from odd to even degrees is $(a_p)\mapsto(a_p+a_{p-1})$ on families of elements of $k$. An expansion treats the direct sum over all integers in the same way.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5), for the periodic theory of a mixed complex, as background (not read; unverified).

The example and its proof are derived here.
