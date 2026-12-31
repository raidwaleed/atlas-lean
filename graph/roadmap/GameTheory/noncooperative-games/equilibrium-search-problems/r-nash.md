# r-NASH: approximate Nash equilibria of an r-player game

Fix a number $r$ of players and a polynomial $p$ with natural-number coefficients. r-NASH with answers of length bounded by $p$ is the following [search relation](../../../TheoryOfComputation/complexity-classes/total-search-problems/search-rel.md) on bitstrings.

A rational number is coded by natural numbers $((a,b),q)$ with $q>0$, which stand for $(a-b)/q$; the code need not be in lowest terms. An instance is a pair of a game and an accuracy $A\ge1$, a natural number. The game is given by the number $n_i\ge1$ of pure strategies of each player $i$ and, for each player, the list of its payoffs at the $n_0n_1\cdots n_{r-1}$ pure strategy profiles, in lexicographic order, as rational codes. An answer is a list of the mixed strategies $\sigma_0,\dots,\sigma_{r-1}$ of the players, each a list of the rational codes of its probabilities. Instances and answers are written as bitstrings with natural numbers, $A$ included, in binary.

- If a bitstring $s$ codes an instance, its answers are the codes, of length at most $p(|s|)$, of the mixed profiles $\sigma$ in which no player gains more than $1/A$ in expected payoff by switching from $\sigma_i$ to a pure strategy.
- Every other bitstring has exactly one answer, the empty bitstring.

This is an additive notion of approximate equilibrium. It is weaker than the well-supported approximate equilibria, in which every pure strategy played with positive probability is within $1/A$ of a best response.

## Sources

- C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, "The Complexity of Computing a Nash Equilibrium", SIAM Journal on Computing 39 (2009), 195–259, §2.1, pp. 199–200, and §3.1, p. 201; preliminary version in STOC 2006, Sections 1 and 2 (not read; unverified).
