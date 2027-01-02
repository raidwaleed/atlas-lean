# Consistent answers to single-atom queries

Let every fact have a key. Call a set of facts consistent if no two distinct facts in it have the same key. A repair of a set $db$ of facts is a maximal (under inclusion) consistent subset of $db$, and a block of $db$ is the set of all facts of $db$ that have the key of some given fact $f \in db$. Then for every set $db$ of facts, finite or infinite, and every property of facts, every repair of $db$ contains a fact with the property if and only if some block of $db$ consists only of facts with the property.

In particular, take a schema with one primary key per relation, and let the key of a fact be its relation name together with its values at the key positions. Let $q$ be a Boolean query consisting of one atom $R(\vec s, \vec t)$, where $\vec s$ fills the key positions and the terms are variables or constants. A fact is an instance of the atom if some substitution of constants for its variables maps the atom to the fact, and $q$ holds in a set of facts if the set contains an instance of the atom. Then $q$ holds in every repair of $db$ if and only if some block of $db$ consists only of instances of the atom; the facts of such a block have relation name $R$.

## Proof sketch

(outline; not compared with the source's proof)

Two distinct facts of $db$ have the same key exactly when they are in the same block. So the repairs of $db$ are the subsets of $db$ with exactly one fact from every block. If some block consists only of facts with the property, every repair contains one of its facts. If no block does, choose from every block a fact without the property: the chosen facts form a repair that contains no fact with the property.

## Remarks

See [First-order rewriting for single-atom queries](first-order-rewriting-for-single-atom-queries.md) for a first-order sentence that expresses the block condition of a single-atom query.

See [Repairs are block selections](repairs-are-block-selections.md) for the description of the repairs of a finite instance.

See [Certainty of a Boolean query under primary keys](consistent-query-answering-under-primary-keys/certainty-of-a-boolean-query-under-primary-keys.md) for the decision problem of whether a Boolean query holds in every repair.

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3 (blocks, repairs and CERTAINTY(q)). Background reference. <https://arxiv.org/pdf/1501.07864v1>
