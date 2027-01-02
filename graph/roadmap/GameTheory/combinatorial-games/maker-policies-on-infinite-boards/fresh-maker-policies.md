# Fresh Maker policies

Let $X$ be an infinite set of cells. A Maker policy $\sigma$ assigns a cell $\sigma(r,M,B)\in X$ to every natural number $r$ and every pair of finite subsets $M,B\subseteq X$. In play, $r$ counts the remaining Maker moves including the current move, and $M$ and $B$ record the cells claimed by Maker and Breaker respectively.

The policy is **fresh** if $\sigma(r,M,B)\notin M\cup B$ for every input. This includes $r=0$, overlapping sets and positions that never arise in play. The policy has no history argument.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

None.

## Expansion

Check the board and move conventions against the cited books and identify exact locators. The policy must be total, not defined only on legal positions.

## Sources

- D. Hefetz, M. Krivelevich, M. Stojaković and T. Szabó, *Positional Games*, Oberwolfach Seminars 44, Birkhäuser, 2014, for the Maker–Breaker game convention (not read; unverified).
- J. Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Cambridge University Press, 2008, for the infinite-board setting (not read; unverified).

The policy notation and the freshness condition on all inputs are defined here.
