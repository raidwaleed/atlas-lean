# Fairness of firing sequences with respect to a family of transition sets

Let $P$ and $T$ be the finite sets of places and transitions, not both empty, of a marked
[Petri net](../../../../place-transition-petri-nets.md), and let $\mathcal F$ be a family of subsets of $T$. Let
$t_0,t_1,\ldots$ be an [infinite firing sequence](fair-firing-sequences.md) from the initial
marking $M_0$, and let $M_0,M_1,\ldots$ be its markings: each $t_n$ is enabled at $M_n$, and its
firing gives $M_{n+1}$.

The sequence is *fair with respect to* $\mathcal F$ if the following holds for each
$A\in\mathcal F$: if $M_n$ enables some member of $A$ for infinitely many indices $n$, then
$t_m\in A$ for infinitely many indices $m$.

Since $T$ is finite, this says: if some member of $A$ is enabled at infinitely many positions,
then some member of $A$, not necessarily the same one, fires infinitely often.

## Sources

- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, "A taxonomy of fairness and temporal logic problems for Petri nets", *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §2, pp. 344–345, and §4, pp. 357–358 (not read; unverified) (fairness and fairness with respect to a family).
