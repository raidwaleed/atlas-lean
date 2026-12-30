# Support of a bag answer to a conjunctive query

Let $Q$ be a conjunctive query without constants or inequalities over a finite relational schema. Every head variable occurs in the body. Let $D$ be a finite bag database on this schema, with values named by natural numbers. Its support $\operatorname{supp}(D)$ is the set database containing exactly the facts of positive multiplicity.

Write $M_Q(D,t)$ for the bag multiplicity of an output tuple $t$ and $Q(E)$ for the set of head tuples of satisfying assignments on a set database $E$. For every tuple $t$ of the head arity,

$$
M_Q(D,t)>0 \quad\Longleftrightarrow\quad t\in Q(\operatorname{supp}(D)).
$$

This includes repeated atoms, the empty database, and Boolean queries, whose only possible answer is the empty tuple. For an empty body there is one assignment on the empty set of body variables, and the empty product is $1$.

## Depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [DB](conjunctive-queries-and-the-chandra-merlin-theor/db.md), for the support as a set database.
- [Answers](answers.md), for set answers of queries without constants.

## Proof depends on

- [Mem answers](mem-answers.md), for the satisfying assignment witnessing membership.

## Expansion

Check the passage between assignments on the body variables and total assignments, including the empty body, and verify the positivity argument for the sum of products.

## Sources

The result is derived here. The citation concerns only the bag-containment convention.

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §4.1, p. 63 (not read; unverified).
