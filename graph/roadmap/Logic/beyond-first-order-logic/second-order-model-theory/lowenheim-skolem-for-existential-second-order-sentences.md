# Löwenheim–Skolem theorem for existential second-order sentences

Let $L$ be a first-order language with equality, let $\kappa$ be an infinite cardinal that is at least the number of symbols of $L$, and let $\Sigma$ be a set of [existential second-order sentences](compactness-for-existential-second-order-sentences.md) over $L$. If all sentences of $\Sigma$ are true in some $L$-structure with infinite universe, then they are all true in some $L$-structure whose universe has cardinality exactly $\kappa$.

## Expansion

Sentences that differ only in the names of the quantified relation symbols are equivalent, so one may assume that $\Sigma$ has at most $\kappa$ sentences. Rename the quantified symbols so that different sentences have none in common, and remove the second-order quantifiers. This gives a set $\Sigma^*$ of first-order sentences over a language $L^*$ with at most $\kappa$ symbols, and the given model of $\Sigma$ expands to an infinite model of $\Sigma^*$. If this model has fewer than $\kappa$ elements, the upward Löwenheim–Skolem theorem gives a model of $\Sigma^*$ of cardinality $\kappa$. Otherwise take $\kappa$ of its elements and close them under the functions of $L^*$ and under one witness for each true existential formula with parameters. This is the proof of the downward theorem. The closure has exactly $\kappa$ elements and is an elementary substructure. The reduct of the new model to $L$ is a model of $\Sigma$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the survey of Väänänen for the Löwenheim–Skolem theorem for existential second-order logic, compare the statement with it and give the place.

## Depends on

- [Compactness theorem for existential second-order sentences](compactness-for-existential-second-order-sentences.md), for the definition of these sentences and their truth

## Proof depends on

- [Upward Löwenheim–Skolem theorem](../../model-theory/upward-lowenheim-skolem-theorem.md)

## Sources

- J. Väänänen, *Second-order and higher-order logic*, Stanford Encyclopedia of Philosophy, substantive revision 31 August 2024, <https://plato.stanford.edu/entries/logic-higher-order/> (not read; unverified).
