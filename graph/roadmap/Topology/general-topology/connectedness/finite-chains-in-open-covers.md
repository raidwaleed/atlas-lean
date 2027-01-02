# Finite chains in open covers of a connected space

Let $X$ be a connected topological space, let $\mathcal{U}$ be a set of open subsets of $X$ with union $X$, and let $x$ and $y$ be points of $X$, which may be equal. Then there are an integer $n \ge 1$ and sets $U_1, \dots, U_n \in \mathcal{U}$ with $x \in U_1$ and $y \in U_n$ such that $U_i \cap U_{i+1} \ne \varnothing$ for all $i$ with $1 \le i \le n - 1$.

## Expansion

Fix $x$, and let $S$ be the set of all points $y$ for which there is such a chain. It contains $x$. If a chain ends in $U_n$, then all points of $U_n$ belong to $S$, so $S$ is open. If a member $U$ of $\mathcal{U}$ contains a point of $S$, then $U$ can be added to the end of a chain for this point, so $U \subseteq S$. Hence a member of $\mathcal{U}$ that contains a point outside $S$ does not meet $S$, and the complement of $S$ is open. As $X$ is connected, $S = X$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Willard for simple chains of open sets in connected spaces, compare the statement with the result there, where more may be asked of the chain, and give the place.

## Depends on

- [Connected space](connected-space.md)

## Proof depends on

None.

## Sources

- S. Willard, *General Topology*, Addison-Wesley, 1970 (not read; unverified).
