# Conflict clauses of a SAT state

Let $S = (\Delta, \Gamma, D)$ be a normal 1-inconsistent [SAT state](unit-resolution-and-sat-solver-states.md) and let $\tau$ be an assignment trail of $S$. A clause $\alpha = \ell_1 \vee \dots \vee \ell_m$, $m \ge 0$, is called a *conflict clause* of $S$ relative to $\tau$ when

- $\Delta \wedge \Gamma \wedge \neg\alpha \vdash \mathrm{false}$ by unit resolution, where $\neg\alpha$ stands for the unit clauses $\bar\ell_1, \dots, \bar\ell_m$; and
- every literal $\ell_i$ is false on $\tau$.

See [Asserting clauses of a SAT state](asserting-clause.md) and [Learning schemes for clause learning](learning-scheme.md).

## Remarks

A literal need not be false on the trail when unit resolution derives its complement. Let $\Delta = \{p,\ \bar a \vee u,\ \bar a \vee \bar u \vee \bar p\}$, without learned clauses and with the single decision $a$. From $\Delta \wedge a$, unit resolution derives $\bar p$ and $a$, the complements of both literals of $p \vee \bar a$. But every trail of this state assigns $p$ at level $0$, so $p$ is true on it, and $p \vee \bar a$ is not a conflict clause, hence not an [asserting clause](asserting-clause.md). This clause is already [absorbed](empowering-and-1-provable-clauses.md) by $\Delta$. This is not part of the definition.

A conflict clause of a state without decisions need not be [1-empowering](empowering-and-1-provable-clauses.md). Let $\Delta = \{p,\ q,\ \bar p \vee \bar q\}$, without learned clauses and without decisions. On the trail that assigns $p$, then $q$, and stops at the conflict on $\bar p \vee \bar q$, the unit clause $\bar p$ is a conflict clause, and it is not 1-empowering with respect to $\Delta$. A trail that assigns $q$ first may instead assign $\bar p$ and stop at the conflict on $p$; relative to that trail $\bar p$ is not a conflict clause. This is not part of the definition.

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.1, Definition 3 (conflict clauses, whose negated literals are among the implications and decisions discovered by unit resolution in the state). The source assumes all states normal (Section 3.1); that falsity is read off one assignment trail is written out here.
