# Finite play and legal reply prefixes

Let $X$ be an infinite board, let $\sigma$ be a [Maker policy](fresh-maker-policies.md) on $X$ and fix an integer $m\ge 1$. A reply list is an infinite sequence $\beta=(\beta_k)_{k\ge 0}$ of cells of $X$.

Starting with $M_0=B_0=\varnothing$, define the position after $k+1$ complete rounds for $0\le k<m$ by

$$M_{k+1}=M_k\cup\{\sigma(m-k,M_k,B_k)\},\qquad B_{k+1}=B_k\cup\{\beta_k\}.$$

Maker moves first in each round. The **final position** for $m$ Maker moves is $(M_m,B_{m-1})$, immediately after the last Maker move. The full-round set $B_m$ includes a reply after that position and is not used in it.

The list is **legal** for this play if $\beta_k\notin M_{k+1}\cup B_k$ for every $0\le k<m-1$. The test uses Maker's updated set and Breaker's previous set. There is no condition on $\beta_{m-1}$ or any later entry. For $m=1$ every list is legal.

## Depends on

- [Fresh Maker policies](fresh-maker-policies.md), for the policy inputs and output; the recursion itself does not assume freshness
- [The union of two finite sets is finite](../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md), for the finite positions

## Proof depends on

None.

## Expansion

Check the order of moves against the cited game conventions and identify exact locators. Distinguish the complete-round recursion from the stopping position before the last reply.

## Sources

- D. Hefetz, M. Krivelevich, M. Stojaković and T. Szabó, *Positional Games*, Oberwolfach Seminars 44, Birkhäuser, 2014, for the Maker–Breaker game convention (not read; unverified).
- J. Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Cambridge University Press, 2008, for the infinite-board setting (not read; unverified).

The infinite reply list, recursive positions, legal prefix and stopping convention are defined here.
