# Assertion level of a clause on an assignment trail

Let $\tau$ be an assignment trail of a [SAT state](unit-resolution-and-sat-solver-states.md), let $\alpha$ be a clause and let $k \ge 0$ be an integer. If $\tau$ assigns the variable of a literal, the level of the literal is the level of this assignment. The *assertion level* of $\alpha$ on $\tau$ at the current level $k$ is

$$\max\bigl(\{0\} \cup \{\, j < k : \text{some literal of } \alpha \text{ has level } j \,\}\bigr).$$

In particular, literals of level at least $k$ and literals whose variable $\tau$ does not assign do not count.

## Remarks

For an [asserting clause](asserting-clause.md) $\alpha$ of a state $(\Delta, \Gamma, D)$ relative to $\tau$, the assertion level is taken at $k = |D|$. It is then the largest level of the literals of $\alpha$ other than the asserted literal, or $0$ if there is no other literal. This is not part of the definition.

See [Clause learning as a proof system](clause-learning-as-a-proof-system.md) for the use of this level in backtracking.

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.1, Definition 4 (assertion level). That levels are read off one assignment trail is written out here.
