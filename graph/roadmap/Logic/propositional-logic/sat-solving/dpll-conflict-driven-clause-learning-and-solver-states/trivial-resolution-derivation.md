# Trivial resolution derivations

Let $F$ be a [CNF formula](../../normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md). A *trivial resolution derivation* of a clause $R$ from $F$ consists of clauses $R_0, R_1, \dots, R_m$ with $m \ge 0$ and $R_m = R$, clauses $C_1, \dots, C_m$ of $F$ and pairwise distinct variables $x_1, \dots, x_m$ such that

- $R_0$ is a clause of $F$; and
- for $1 \le i \le m$, one of the clauses $R_{i-1}$ and $C_i$, called $P_i$, contains the literal $x_i$, the other, called $N_i$, contains $\bar x_i$, and $R_i$ is the [resolvent](../../resolution/resolvent.md) of $P_i$ and $N_i$ on $x_i$.

## Remarks

The clauses $R_0, C_1, R_1, \dots, C_m, R_m$ form a [resolution derivation](../../resolution-size-and-width/is-resolution-derivation.md) from $F$ that does not use the weakening rule. This is not part of the definition.

In clause learning, $F$ is the knowledge base $\Delta \wedge \Gamma$ of a [SAT state](unit-resolution-and-sat-solver-states.md) $(\Delta, \Gamma, D)$. This is not part of the definition.

See [Empowering conflict clauses have trivial resolution derivations](empowering-conflict-clauses-have-trivial-resolution-derivations.md) for a use of the notion.

## Sources

- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with restarts", revised version of the paper in *Principles and Practice of Constraint Programming (CP 2009)*, LNCS 5732, Springer, 2009, pp. 654–668, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>, Section 3.1 (the notion of trivial resolution derivation, after Definition 3).
