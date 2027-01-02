# Isomorphism of conjunctive queries with repeated atoms

Let $Q,Q'$ be [conjunctive queries](conjunctive-queries-and-the-chandra-merlin-theor/cq.md) without constants and without inequalities, in which every head variable occurs in the body, over the same schema and of the same output arity. An **isomorphism** for bag semantics is a [bijection](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md) from the variables occurring in $Q$ to those occurring in $Q'$ that satisfies both conditions:

- The renamed head of $Q$ is the head of $Q'$ in the same order, including repeated positions.
- For every atom, its number of [occurrences](../../../../SetTheory/lists-and-multisets/multiplicities-and-repetitions-in-multisets/a-type-of-multiset-occurrences/a-type-of-multiset-occurrences.md) in the renamed body of $Q$ equals its number in the body of $Q'$. Renaming affects neither relation names nor argument order.

The queries are isomorphic if such a bijection exists. When both variable sets are empty, the only bijection is the empty one, and the condition is that the bodies are equal as multisets of atoms.

## Remarks

- The queries with head $x$ and bodies $R(x)$ and $R(x),R(x)$ admit inverse variable maps that preserve the sets of atoms, but they are not isomorphic in this sense.
- Matchings of body positions, which distinguish the copies of an atom, are on the page [Matching body positions after a variable map](matching-body-positions-after-a-variable-map.md). The criterion with mappings in both directions is on the page [Mutual surjections on query occurrences](mutual-surjections-on-query-occurrences.md).

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §3.2 (the body as a bag of atoms, distinguished variables, p. 62), §4.2 (containment mappings and onto containment mappings, pp. 63–64) and §5 (isomorphic queries, p. 65), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
