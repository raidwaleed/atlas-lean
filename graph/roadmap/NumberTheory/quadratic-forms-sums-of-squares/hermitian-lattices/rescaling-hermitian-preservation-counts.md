# Rescaling a Hermitian form at finite precision

Let $R$ be a discrete valuation ring with uniformizer $\pi$ and residue field of
size $q$. Let $S$ be a commutative $R$-algebra free of rank two over $R$ with
an $R$-algebra involution $s\mapsto\bar s$. For $m\ge 1$, let $A$ be an
$m\times m$ matrix over $S$ with $A=\overline A^{\mathsf T}$. At each positive
integer precision $j$, write $S_j=S/\pi^j S$ and set

$$
H_j(A)=\{X\in M_m(S_j):X^{\mathsf T}A\overline X=A\text{ in }M_m(S_j)\},
\qquad C_j(A)=q^{-jm^2}\#H_j(A).
$$

Here the bar acts entrywise and $A$ is reduced modulo $\pi^j$. Neither $A$
nor $X$ is required to be invertible.

For $b=u\pi^k$ with $u\in R^\times$ and integers $N>k\ge 0$, reduction gives
a surjection

$$
H_N(bA)\longrightarrow H_{N-k}(A)
$$

with exactly $q^{2km^2}$ elements in each fiber. In particular,

$$
C_N(bA)=q^{km^2}C_{N-k}(A).
$$

## Depends on

- [Discrete valuation rings](../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for the rank of $S$ over $R$.

## Proof depends on

- [Cardinality of quotients of a DVR by powers of its maximal ideal](../../../RingTheory/valuation-rings/quotients-and-finite-algebras-of-dvrs/nat-card-quotient-maximal-ideal-pow.md)

## Expansion

Relate the two congruences entry by entry, then count the lifts of a matrix
without imposing an invertibility condition. Include the case $k=0$.

## Sources

The finite-precision formula is derived here. The conventions for counting
[preserving endomorphisms](hermitian-lattice-definitions/preserving-end.md)
and [normalizing their number](hermitian-lattice-definitions/normalized-count.md)
are those of the Hermitian lattice definitions.
