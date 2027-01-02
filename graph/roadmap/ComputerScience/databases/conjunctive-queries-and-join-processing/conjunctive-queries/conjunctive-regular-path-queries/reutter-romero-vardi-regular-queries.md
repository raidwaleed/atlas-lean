# Reutter-Romero-Vardi: containment of regular queries is 2EXPSPACE-complete

Regular queries, nonrecursive Datalog programs over graph databases extended with transitive closure of binary predicates, have a 2EXPSPACE-complete containment problem, one exponential above unions of conjunctive two-way regular path queries.

**Theorem (Reutter, Romero and Vardi, 2017).** A *graph database* over a finite alphabet $\Sigma$ is a finite directed edge-labelled graph, viewed as a relational structure with one binary relation per letter; for each letter $a$ the inverse relation $a^{-}$ is also available as a binary extensional predicate, and so is the identity relation $\mathrm{Id} = \{(v, v) : v \in V\}$ on the set $V$ of all vertices, isolated ones included. (It is needed for the empty path, which relates every vertex to itself; a rule over the edge relations alone returns no isolated vertex.) A *regular query* is a nonrecursive Datalog program over these binary predicates, with intensional predicates of arbitrary arity, whose rule bodies may contain, besides ordinary atoms, *transitive closure atoms* $P^{+}(x, y)$ for binary predicates $P$ (extensional or intensional), with the usual semantics; the query is the relation computed for a distinguished goal predicate of some fixed arity $r \ge 0$. Every union of conjunctive two-way regular path queries (and every union of conjunctive nested two-way regular path queries) is expressible as a regular query. Deciding, given regular queries $\Pi_1, \Pi_2$ with goal predicates of the same arity, whether $\Pi_1(G) \subseteq \Pi_2(G)$ for every graph database $G$, is $2\mathsf{EXPSPACE}$-complete.

## Expansion

For the upper bound, a counterexample to containment can be taken to be an *expansion* of $\Pi_1$: rules are chosen for the intensional predicates, and every transitive closure atom is replaced by a finite chain, each link of which is a fresh copy of an expansion of the closed predicate, while an atom $\mathrm{Id}(x, y)$ identifies $x$ and $y$. As in the C2RPQ case the proof combines automata, which read encodings of such databases, with the homomorphism techniques for conjunctive queries, but the constructions are more involved and give doubly exponential space, one exponential more. It is not enough to replace the closures by nested regular path atoms: the closure of a predicate defined by a join repeats the whole pattern of the join, with its shared variables, and a path expression with tests at single nodes does not see such a pattern. The lower bound encodes runs of Turing machines using doubly exponential space, where nested transitive closures let a polynomial-size query compare cells of configurations of doubly exponential length.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonrecursive Datalog with transitive closure atoms and the expansions of such programs.
- The automata-based containment test for unions of C2RPQs via expansions and two-way automata, and its extension to expansions in which the closures of joins are unfolded.
- The encoding of doubly-exponential-space computations for the lower bound.

## Depends on

- [Graph databases and regular path queries](../../../datalog/graph-databases-and-regular-path-queries.md)

## Proof depends on

- [Graph databases and regular path queries](../../../datalog/graph-databases-and-regular-path-queries.md)
- [Calvanese-De Giacomo-Lenzerini-Vardi: containment of conjunctive two-way RPQs is EXPSPACE-complete](calvanese-et-al-c2rpq-containment.md)
- [The class EXPSPACE](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)

## Sources

- J. L. Reutter, M. Romero and M. Y. Vardi, "Regular queries on graph databases", Theory of Computing Systems 61(1) (2017), pp. 31–83, [doi:10.1007/s00224-016-9676-2](https://doi.org/10.1007/s00224-016-9676-2) (2EXPSPACE-completeness of containment of regular queries, stated in the abstract).
- M. Y. Vardi, "A theory of regular queries", Proceedings of the 35th ACM Symposium on Principles of Database Systems (PODS 2016), [pdf](https://www.cs.rice.edu/~vardi/papers/pods16.pdf) (Theorem 7 and the remarks on its proof).
