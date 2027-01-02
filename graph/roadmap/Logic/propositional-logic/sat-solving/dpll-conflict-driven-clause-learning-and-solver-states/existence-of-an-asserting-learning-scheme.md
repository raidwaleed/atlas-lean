# Existence of an asserting learning scheme

There is an [asserting learning scheme](asserting-learning-scheme.md), that is, a function that assigns to every normal 1-inconsistent [SAT state](unit-resolution-and-sat-solver-states.md) $S = (\Delta, \Gamma, D)$ with $|D| > 0$ and every assignment trail $\tau$ of $S$ an [asserting clause](asserting-clause.md) of $S$ relative to $\tau$.

## Proof sketch

Let $D = \langle \ell_1, \dots, \ell_k \rangle$ with $k \ge 1$, and choose the clause $\alpha = \bar\ell_1 \vee \dots \vee \bar\ell_k$ for every trail $\tau$ of $S$. The unit clauses of $\neg\alpha$ are the decisions $\ell_1, \dots, \ell_k$, so $\Delta \wedge \Gamma \wedge \neg\alpha$ is $\Delta \wedge \Gamma \wedge D$, which is 1-inconsistent because $S$ is. Since $S$ is normal, $\tau$ assigns each decision $\ell_i$ at level $i$, and it assigns each variable at most once. So every literal of $\alpha$ is false on $\tau$, and $\bar\ell_k$ is the only one of level $k = |D|$.

The proof uses [Unit resolution and SAT-solver states](unit-resolution-and-sat-solver-states.md).

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.2 (asserting learning schemes). The proof sketch is written out here.
