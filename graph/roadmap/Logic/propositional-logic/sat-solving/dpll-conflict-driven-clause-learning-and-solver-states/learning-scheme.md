# Learning schemes for clause learning

A *learning scheme* is a function that assigns to every pair $(S, \tau)$ a [conflict clause](conflict-clauses-and-asserting-clauses.md) of $S$ relative to $\tau$, where $S = (\Delta, \Gamma, D)$ ranges over the normal 1-inconsistent [SAT states](unit-resolution-and-sat-solver-states.md) with $|D| > 0$ and $\tau$ over the assignment trails of $S$.

See [Asserting learning schemes](asserting-learning-scheme.md).

## Remarks

[Clause learning](clause-learning-as-a-proof-system.md) learns a clause at such states. At a 1-inconsistent state without decisions it reports unsatisfiability instead. This is not part of the definition.

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.2 (learning schemes). That learning schemes are restricted to states with a decision, where Algorithm 1 asks for them, and that they take an assignment trail as input, are written out here.
