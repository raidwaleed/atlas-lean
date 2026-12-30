# The cyclic complex of a connective mixed complex is the Connes total

Let $(C,b,B)$ be a [mixed complex graded over $\mathbb N$](../mixed-complexes/mixed-complex.md) of modules over a commutative ring, extended by $0$ to negative degrees, and let $CC(C)$ be its [cyclic complex](cyclic-negative-and-periodic-complexes.md). The [Connes bicomplex](../connes-bicomplexes-and-sbi-data-for-mixed-comple/connes-double-data.md) has the module $C_{q-p}$ in the place $(p,q)$ for $0\le p\le q$ and $0$ in all other places; its horizontal differential, from $(p,q)$ to $(p-1,q)$, is $B$, and its vertical differential, from $(p,q)$ to $(p,q-1)$, is $(-1)^pb$. On its total complex the differential is the horizontal one plus $(-1)^p$ times the vertical one.

The map that sends $xu^{-p}\in CC_n(C)$, with $x\in C_{n-2p}$, to the element $x$ in the place $(p,n-p)$ is an isomorphism of $CC(C)$ onto this total complex. Under it

1. the inclusion $C\to CC(C)$, $x\mapsto xu^0$, is the inclusion of the column $p=0$;
2. multiplication by $u$, $CC_n(C)\to CC_{n-2}(C)$, is the projection onto the columns $p\ge1$ followed by the identification of the place $(p,q)$ with the place $(p-1,q-1)$.

## Depends on

- [Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex](cyclic-negative-and-periodic-complexes.md)
- [Connes bicomplex of a mixed complex](../connes-bicomplexes-and-sbi-data-for-mixed-comple/connes-double-data.md)
- [Total complex of the Connes bicomplex](../connes-bicomplexes-and-sbi-data-for-mixed-comple/generic-mixed-connes-total.md)

## Proof depends on

None.

## Expansion

The proof compares the two differentials on each summand. An expansion identifies the maps $I$, $S$ and $B$ of the declared [SBI diagram](../connes-bicomplexes-and-sbi-data-for-mixed-comple/sbi-diagram.md) with those of the [exact sequences](exact-sequences-of-the-cyclic-theories.md) of this folder, with the sign of the connecting map.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Cyclic Homology of Algebras](https://doi.org/10.1007/978-3-662-11389-9_2), for the bicomplex and its total complex (not read; unverified).

The comparison in this form is derived here.
