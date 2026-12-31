# The finest common coarsening of two valuations of a field

Let $K$ be a field and let $v$ and $w$ be valuations of $K$ with valuation rings $A$ and $B$. A valuation of $K$ is a coarsening of $v$ if its valuation ring contains $A$; the trivial valuation, with valuation ring $K$, is allowed. Put $C = \{ab : a \in A,\ b \in B\}$. Then:

1. $C$ is a valuation subring of $K$, and every subring of $K$ that contains $A$ and $B$ contains $C$. So $C$ is the valuation ring of the finest common coarsening of $v$ and $w$.
2. The maximal ideal $\mathfrak{m}_C$ of $C$ is contained in $A \cap B$ and is a prime ideal of $A$ and of $B$. Every subset of $A \cap B$ that is a prime ideal both of $A$ and of $B$ is contained in $\mathfrak{m}_C$.
3. $C$ is the localisation of $A$ at $\mathfrak{m}_C$ and the localisation of $B$ at $\mathfrak{m}_C$, as subrings of $K$.

The valuations $v$ and $w$ are called independent if $C = K$. So they are independent if and only if $\{0\}$ is the only subset of $A \cap B$ that is a prime ideal both of $A$ and of $B$.

## Expansion

The set $C$ is the union of the subgroups $aB$ with $a \in A$. Any two of them are comparable, because $B$ is a valuation ring, so the union is closed under addition; hence it is a ring, and as it contains $A$ it is a valuation ring. An element $x \ne 0$ of $\mathfrak{m}_C$ lies in $A$, since otherwise $x^{-1} \in A \subseteq C$. Let $\mathfrak{p}$ be a prime ideal both of $A$ and of $B$. The localisations of $A$ and of $B$ at $\mathfrak{p}$ are valuation rings with maximal ideal $\mathfrak{p}$. A valuation ring of $K$ is determined by its maximal ideal, so the two localisations are equal and contain $C$, and $\mathfrak{p} \subseteq \mathfrak{m}_C$ follows. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Engler and Prestel for dependent and independent valuations and their common coarsenings, compare the statement and the definition of independent valuations with it, the case of the trivial valuation included, and give the place.

## Depends on

- [Valuation subrings of a field](../discrete-valuation-rings/valuation-subring.md)
- [Composite valuation and coarsening of higher-rank valuations](../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md), for coarsenings
- [Localizing a valuation subring at a prime inside its field](prime-localization-as-a-valuation-subring.md)

## Proof depends on

- [Intermediate rings above a valuation subring are valuation subrings](valuation-overrings.md)

## Related topics

- [Rank of a Krull valuation and correspondence with convex subgroups](../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/krull-valuation-rank-and-convex-subgroups.md)

## Sources

- A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer, 2005 (not read; unverified).
