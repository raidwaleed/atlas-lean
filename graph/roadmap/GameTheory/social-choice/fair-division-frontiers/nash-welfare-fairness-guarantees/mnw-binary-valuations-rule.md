# Maximum Nash welfare with binary valuations and a fixed lexicographic tie-break is fair and group-strategyproof

Throughout, $N = \{1, \dots, n\}$ is a finite set of agents and $M$ a finite set of indivisible goods; agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$. Assume binary valuations. Consider the deterministic rule that, for a fixed order of the agents, returns a maximum Nash welfare allocation whose utility vector is lexicographically greatest in that order (maximize $v_1(X_1)$, then $v_2(X_2)$, and so on), allocating exactly the goods that some agent desires; goods desired by nobody stay unallocated. Every allocation that this rule may return is EF1 and Pareto optimal, and the rule is group-strategyproof: no nonempty coalition of agents can misreport their desired sets so that all of them strictly gain.

## Proof sketch

EF1 and Pareto optimality hold for every maximum Nash welfare allocation. Group-strategyproofness is proved by showing that a deviating coalition cannot raise the true utilities of all its members under the fixed tie-breaking.

## Depends on

- [Is Binary](is-binary.md)
- [Desired Goods](desired-goods.md)
- [Maximum Nash welfare allocation](../../../cooperative-games/fair-division-of-indivisible-goods/maximum-nash-welfare-and-pareto-optimality/is-max-nash-welfare.md)
- [Pareto-optimal allocation](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-pareto-optimal.md)
- [Is EF1](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-ef1.md)

## Proof depends on

- [Binary additive valuations](binary-additive-valuations.md)
- [Maximum Nash welfare implies EF1](../../../cooperative-games/fair-division-of-indivisible-goods/maximum-nash-welfare-and-ef1/is-ef1-of-is-max-nash-welfare.md)
- [Refined maximum Nash welfare allocations are Pareto optimal](../../../cooperative-games/fair-division-of-indivisible-goods/maximum-nash-welfare-and-pareto-optimality/is-pareto-optimal-of-is-max-nash-welfare.md)

## Remarks

The source's claims beyond the statement above. For binary additive valuations, Halpern, Procaccia, Psomas and Shah also state the following (Lemma 3, Algorithm 1 and Corollary 1 in the numbering of arXiv:2007.06073v2) (not read; unverified):

- **Leximin** (Lemma 3). The maximum Nash welfare allocations are exactly the leximin allocations. The achievable utility vectors are those of bipartite matchings between agents and desired goods with capacities, so the two notions coincide.
- **Computation** (Algorithm 1). The rule above is computable in polynomial time: flow-based algorithms find a maximum Nash welfare allocation, and the tie-breaking step then walks to the lexicographically greatest utility vector. For the first step, see also Darmann and Schauer below.
- **A randomized rule** (Corollary 1), different from the deterministic rule above. Randomizing over maximum Nash welfare allocations yields, in polynomial time, a rule that is ex ante envy-free, ex ante Pareto optimal, ex ante group-strategyproof and ex post EF1. A fractional maximum Nash welfare allocation is ex ante envy-free and Pareto optimal, and it can be decomposed into integral maximum Nash welfare allocations that are each EF1.

## Sources

- D. Halpern, A. D. Procaccia, A. Psomas, N. Shah, "Fair Division with Binary Valuations: One Rule to Rule Them All", Web and Internet Economics (WINE 2020), Lecture Notes in Computer Science, Springer, 2020, 370-383 (numbering of arXiv:2007.06073v2): Theorem 1, for the rule of Definition 8, with the group strategyproofness of Definition 7.
- A. Darmann, J. Schauer, "Maximizing Nash product social welfare in allocating indivisible goods", European Journal of Operational Research 247(2) (2015).
