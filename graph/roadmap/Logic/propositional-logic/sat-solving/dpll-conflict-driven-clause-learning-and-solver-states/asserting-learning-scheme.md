# Asserting learning schemes

A [learning scheme](learning-scheme.md) is called *asserting* when, for every normal 1-inconsistent [SAT state](unit-resolution-and-sat-solver-states.md) $S = (\Delta, \Gamma, D)$ with $|D| > 0$ and every assignment trail $\tau$ of $S$, the clause that it assigns to $(S, \tau)$ is an [asserting clause](asserting-clause.md) of $S$ relative to $\tau$.

See [Existence of an asserting learning scheme](existence-of-an-asserting-learning-scheme.md) for an example.

## Remarks

The first-UIP scheme is asserting; see [1-UIP conflict analysis yields an asserting, RUP, trivial-resolution clause](../../../proof-theory/proof-complexity/extended-frege-and-bounded-arithmetic/cdcl-and-certified-clausal-proofs/first-uip-clause-is-asserting-and-derivable.md) for the clause that it chooses. This is not part of the definition.

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.2 (asserting learning schemes, the first-UIP scheme); Section 5, Corollary 1 (the first-UIP scheme).
