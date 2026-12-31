# PURE-POTENTIAL: pure Nash equilibria of a game with an exact potential

PURE-POTENTIAL is the following [search relation](../../../TheoryOfComputation/complexity-classes/total-search-problems/search-rel.md) on bitstrings.

A rational number is coded by natural numbers $((a,b),q)$ with $q>0$, which stand for $(a-b)/q$. An instance is a pair of a game and a table $\Phi$. The game is given by the numbers $n_0,\dots,n_{r-1}\ge1$ of pure strategies of its $r$ players and, for each player $i$, the list of its costs $c_i(s)$ at the $n_0n_1\cdots n_{r-1}$ pure strategy profiles $s$, in lexicographic order, as rational codes; the number $r$ of players is part of the instance. The table lists rational codes of numbers $\Phi(s)$ in the same order, and must be an exact potential of the costs: whenever $s'$ differs from $s$ only in the strategy of player $i$,

$$c_i(s')-c_i(s)=\Phi(s')-\Phi(s).$$

An answer is a list $(s_0,\dots,s_{r-1})$ of pure strategies, one for each player. Instances and answers are written as bitstrings with natural numbers in binary.

- If a bitstring codes an instance, its answers are the codes of the pure Nash equilibria $s$ of the game: $c_i(s)\le c_i(s')$ for every player $i$ and every $s'$ that differs from $s$ only in the strategy of player $i$.
- Every other bitstring has exactly one answer, the empty bitstring. In particular this holds when the table is not an exact potential of the costs.

## Sources

- D. Monderer and L. S. Shapley, "Potential Games", Games and Economic Behavior 14 (1996), 124–143, §2, for exact potentials (not read; unverified). The search problem is defined here, with costs in place of payoffs.
