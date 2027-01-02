# Asserting clauses of a SAT state

Let $S = (\Delta, \Gamma, D)$ be a normal 1-inconsistent [SAT state](unit-resolution-and-sat-solver-states.md) and let $\tau$ be an assignment trail of $S$. A [conflict clause](conflict-clauses-and-asserting-clauses.md) $\alpha$ of $S$ relative to $\tau$ is called *asserting* when $|D| > 0$ and exactly one literal of $\alpha$ has level $|D|$. This literal is the *asserted literal* of $\alpha$. Here the level of a literal is the level at which $\tau$ assigns its variable, and repeated occurrences of a literal count once. In particular, a state without decisions has no asserting clause.

See [Assertion level of a clause on an assignment trail](assertion-level.md) and [Existence of an asserting learning scheme](existence-of-an-asserting-learning-scheme.md).

## Remarks

At a 1-inconsistent state without decisions there is no lower level to return to, and [clause learning](clause-learning-as-a-proof-system.md) reports unsatisfiability there without learning a clause. This is not part of the definition.

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.1, Definition 4 (asserting clauses). The source states Definition 4 for every 1-inconsistent state and assumes all states normal (Section 3.1); that levels are read off one assignment trail, and that asserting clauses are restricted to states with a decision, where Algorithm 1 asks for them, are written out here.
