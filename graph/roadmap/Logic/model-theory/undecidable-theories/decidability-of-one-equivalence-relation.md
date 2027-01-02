# Decidability of the theory of one equivalence relation

Consider the first-order language with equality whose only other symbol is a binary relation symbol $E$. An *equivalence structure* is a nonempty set, finite or infinite, on which $E$ is interpreted by an [equivalence relation](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md). The *quantifier rank* of a formula is the largest depth to which its quantifiers are nested.

Let $q \ge 1$ be an integer and let $\varphi$ be a sentence of this language of quantifier rank at most $q$. If $\varphi$ is true in every equivalence structure with at most

$$\frac{q^2 (q+1)}{2}$$

elements, then $\varphi$ is true in every equivalence structure. In particular, the theory of one equivalence relation, that is, the set of sentences that are true in all equivalence structures, is decidable.

## Expansion

In an equivalence structure, delete all but $q$ elements of every class with more than $q$ elements. Then, for each $i$ with $1 \le i \le q$, delete all but $q$ of the classes with $i$ elements if there are more than $q$ of them. At most $q(1 + 2 + \dots + q)$ elements remain. In the Ehrenfeucht–Fraïssé game with $q$ rounds between the old and the new structure, the Duplicator repeats the corresponding element if the Spoiler repeats one. Otherwise the Duplicator chooses a new element, in the corresponding class if the class has already been touched, and else in an untouched class for which the minimum of $q$ and the number of elements is the same. So the two structures satisfy the same sentences of quantifier rank at most $q$. To decide a sentence, one checks it in the finitely many equivalence structures, up to isomorphism, of the size allowed. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Janiczak's article for the decidability of the theory of one equivalence relation, compare the statement with it, in particular whether the article gives a bound on the size of the structures, and give the place.

## Depends on

- [Equivalence relation](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)
- [Interpreting a first-order language](../first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Sources

- A. Janiczak, "Undecidability of some simple formalized theories", *Fundamenta Mathematicae* 40 (1953), 131–139 (not read; unverified).
