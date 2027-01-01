# Horn formula for the maximum pseudo-RAF

Let $Q = (X, \mathcal R, C, F)$ be a catalytic reaction system with a finite set $X$ of molecule types, a finite set $\mathcal R$ of reactions, a catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. Each $r \in \mathcal R$ has a set $\rho(r) \subseteq X$ of reactants and a set $\pi(r) \subseteq X$ of products. A set $\mathcal R' \subseteq \mathcal R$ is a [pseudo-RAF](pseudo-raf-sets-and-the-alternating-maxraf-algorithm.md) when for every $r \in \mathcal R'$ all reactants of $r$ and some $x$ with $(x, r) \in C$ lie in $F \cup \bigcup_{q \in \mathcal R'} \pi(q)$.

Let $\Psi$ be the propositional formula with a variable $a_x$ for each $x \in X \setminus F$ and a variable $o_r$ for each $r \in \mathcal R$ that is the conjunction of the following clauses:

- for each $x \in X \setminus F$, the clause $\bigwedge_{r \,:\, x \in \pi(r)} o_r \Rightarrow a_x$;
- for each $r \in \mathcal R$ and each $x \in \rho(r) \setminus F$, the clause $a_x \Rightarrow o_r$;
- for each $r \in \mathcal R$ without a catalyst in $F$, the clause $\bigwedge_{x \,:\, (x, r) \in C} a_x \Rightarrow o_r$.

An empty conjunction is true. Each clause has exactly one positive literal, so $\Psi$ is a [Horn formula](../../../../Logic/propositional-logic/horn-satisfiability/is-horn.md). It has a least model, that is, a satisfying assignment whose set of true variables is contained in that of every satisfying assignment, and the set of the reactions $r$ for which $o_r$ is false in the least model is the maximum pseudo-RAF of $Q$: a pseudo-RAF that contains every pseudo-RAF.

## Depends on

- [Pseudo-RAF sets and the alternating maxRAF algorithm](pseudo-raf-sets-and-the-alternating-maxraf-algorithm.md): the definition of a pseudo-RAF.
- [Horn formula](../../../../Logic/propositional-logic/horn-satisfiability/is-horn.md)

## Proof depends on

None.

## Proof sketch

Assigning true to all variables satisfies $\Psi$. If two assignments satisfy a clause with exactly one positive literal, then so does their conjunction, so $\Psi$ has a least model.

Let an assignment satisfy $\Psi$ and let $\mathcal R' = \{r : o_r \text{ is false}\}$. For $r \in \mathcal R'$, the second clauses give that $a_x$ is false for each $x \in \rho(r) \setminus F$, and by the first clauses each such $x$ is a product of some reaction of $\mathcal R'$. By the third clause $r$ has a catalyst that lies in $F$ or has $a_x$ false, and in the second case it is again a product of some reaction of $\mathcal R'$. So $\mathcal R'$ is a pseudo-RAF. Conversely, for a pseudo-RAF $\mathcal R'$ let $o_r$ be true exactly for $r \notin \mathcal R'$ and $a_x$ true exactly for the $x \notin F$ that no reaction of $\mathcal R'$ produces. This assignment satisfies $\Psi$, so every $o_r$ that is true in the least model has $r \notin \mathcal R'$.

## Remarks

The clauses of $\Psi$ have at most $|X| + |\mathcal R| + |C| + \sum_{r \in \mathcal R} (2|\rho(r)| + |\pi(r)|)$ literals in total, and unit propagation finds the least model in time linear in the length of the formula. This needs no closure of the food set under the reactions. This is not part of the statement.

## Sources

- W. Hordijk, J. I. Smith, M. Steel, "Algorithms for detecting and analysing autocatalytic sets", Algorithms for Molecular Biology (2015), section "Pseudo-RAFs and their use in a modified RAF algorithm" and Appendix (HORN-SAT formulation), <https://doi.org/10.1186/s13015-015-0042-8>, PMCID PMC4428007.
