# Negative and periodic cyclic homology as limits

Let $(C,b,B)$ be a mixed complex over a commutative ring, without any bound on the degrees, and let $\varprojlim^1$ be the first derived functor of the limit of towers of modules $A_1\leftarrow A_2\leftarrow\cdots$, that is, the cokernel of the difference map $\prod_rA_r\to\prod_rA_r$ that sends $(a_r)_r$ to $(a_r-\text{image of }a_{r+1})_r$. For all $n\in\mathbb Z$ there are natural short exact sequences:

1. with the complexes $CC^-(C)/u^NCC^-(C)$ and the projections between them, $N\ge1$,

    $$
    0\to\varprojlim_N{}^{\!1}H_{n+1}\bigl(CC^-(C)/u^N\bigr)\to HC^-_n(C)\to\varprojlim_NH_n\bigl(CC^-(C)/u^N\bigr)\to0 ;
    $$

2. with the periodicity maps $S:HC_{m+2}(C)\to HC_m(C)$ of the [exact sequences](exact-sequences-of-the-cyclic-theories.md),

    $$
    0\to\varprojlim_r{}^{\!1}HC_{n+1+2r}(C)\to HP_n(C)\to\varprojlim_rHC_{n+2r}(C)\to0 ,
    $$

    where $HP_n(C)\to HC_{n+2r}(C)$ sends the class of $x$ to the class of $u^{-r}x$.

So the limit of the homology groups alone gives $HC^-_n(C)$ or $HP_n(C)$ if and only if the $\varprojlim^1$ term is $0$. For this it is enough that the maps between the homology groups in degree $n+1$ are surjective, that is, the maps $H_{n+1}(CC^-(C)/u^{N+1})\to H_{n+1}(CC^-(C)/u^N)$ for all $N$, or the maps $S:HC_{n+3+2r}(C)\to HC_{n+1+2r}(C)$ for all $r$. The maps between the complexes themselves are always surjective, and this does not imply it.

## Depends on

- [Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex](cyclic-negative-and-periodic-complexes.md)
- [Exact sequences between Hochschild, cyclic, negative and periodic cyclic homology](exact-sequences-of-the-cyclic-theories.md), for $S$
- [The first derived limit of a tower](../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../homology-sequences-and-functoriality/long-exact-homology-sequence.md)
- [Mittag-Leffler towers have vanishing $\varprojlim^1$](../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md), for the case of surjective maps between the homology groups

## Related results

- [The cohomology of a derived limit of complexes](../../../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md): the general form for inverse systems

## Expansion

The proof has two steps: the exact sequence $0\to\varprojlim K_r\to\prod K_r\to\prod K_r\to0$ for a tower of complexes with surjective maps, and the description of $CC^-(C)$ and $CP(C)$ as limits of such towers.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5), for the periodic theory as a limit of the cyclic one, as background (not read; unverified).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Hochschild and Cyclic Homology” (not read; unverified).

The statement in this form and its proof are derived here.
