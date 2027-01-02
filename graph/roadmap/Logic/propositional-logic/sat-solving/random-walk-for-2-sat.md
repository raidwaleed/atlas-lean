# Papadimitriou's random walk for 2-satisfiability

A *literal* is a Boolean variable $x$ or its negation $\neg x$. A *clause* is a finite set of literals, and an assignment of truth values to the variables satisfies it if it makes at least one of its literals true. Let $F$ be a finite set of clauses with at most two literals each, whose variables are among $x_1, \dots, x_n$, where $n \ge 1$, and suppose that some assignment satisfies every clause in $F$.

Consider the following random walk on the assignments of truth values to $x_1, \dots, x_n$. It starts at any assignment. If the present assignment satisfies every clause in $F$, the walk stops. Otherwise, a clause in $F$ that the present assignment does not satisfy is chosen by a fixed rule, which may depend on all earlier steps of the walk; then one of the literals of this clause is drawn at random, each with the same probability whatever the earlier steps were, and the value of its variable is changed.

Then the walk stops with probability $1$, and the expected number of changes before it stops is at most $n^2$. In particular, by Markov's inequality, the probability that it makes more than $2 n^2$ changes is at most $1/2$.

## Expansion

Fix an assignment $a$ that satisfies every clause in $F$, and let $D$ be the number of variables at which the present assignment differs from $a$. If $D = 0$, the walk has stopped. A clause that the present assignment does not satisfy contains a literal that $a$ makes true, and a change of the variable of this literal lowers $D$ by $1$. As the clause has at most two literals, a step lowers $D$ by $1$ with probability at least $1/2$, and otherwise it raises $D$ by $1$. A computation shows that each step lowers the expected value of $D (2n - D)$ by at least $1$. This quantity is never negative and is at most $n^2$ at the start, so the expected number of steps is at most $n^2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Papadimitriou's article for the random walk for formulas with two literals in a clause, compare the statement with it, in particular the rule that chooses the clause and the bound on the expected number of steps, and give the place.

## Depends on

- [Satisfaction of a clause](../normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-2.md)
- [Satisfiability of a CNF formula](../normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfsat.md)
- [2-CNF formulas](../2-satisfiability/is-two-cnf.md)

## Proof depends on

None.

## Related topics

- [Schöning's random-walk trial](../../../ComputerScience/randomized-algorithms/exponential-time-k-sat-algorithms/schoening-random-walk-trial.md)

## Sources

- C. H. Papadimitriou, "On selecting a satisfying truth assignment", in *Proceedings of the 32nd Annual Symposium on Foundations of Computer Science (FOCS)*, IEEE, 1991, 163–169 (not read; unverified).
- R. Motwani and P. Raghavan, *Randomized Algorithms*, Cambridge University Press, 1995 (not read; unverified).
