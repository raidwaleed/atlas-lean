# Word problem of a monoid with a finite convergent rewriting system

Let $A$ be a finite alphabet and let $R$ be a finite set of [rewriting rules](rule.md) over $A$, that is, of pairs $(l, r)$ of words in $A^*$. Write $x \to_R y$ if $x$ rewrites to $y$ in [one step](step.md) of $R$, that is, if $x = u l v$ and $y = u r v$ for a rule $(l, r) \in R$ and words $u, v \in A^*$, and let $\to_R^*$ be the reflexive and transitive closure of $\to_R$. Suppose that $R$ is *convergent*, that is,

1. there is no infinite sequence $x_0 \to_R x_1 \to_R x_2 \to_R \cdots$, and
2. whenever $x \to_R^* y$ and $x \to_R^* z$, there is a word $w$ with $y \to_R^* w$ and $z \to_R^* w$.

A word is *irreducible* if no rule of $R$ can be applied to it. Let $M$ be the [monoid presented by $A$ and the relations $l = r$](../../../GroupTheory/semigroups-and-monoids/monoids-presented-by-generators-and-relations/quotient-of-the-word-monoid-by-defining-relations.md) with $(l, r) \in R$.

Then every element of $M$ is represented by exactly one irreducible word. For every word $x \in A^*$, each sequence of rewriting steps that starts at $x$ and is continued as long as a rule can be applied ends at the irreducible word that represents the same element as $x$. In particular, there is an algorithm that decides, for two words $x, y \in A^*$, whether they represent the same element of $M$: it computes the two irreducible words in this way and compares them.

## Expansion

Two words represent the same element of $M$ if and only if one can be transformed into the other by finitely many rewriting steps and inverses of rewriting steps, since this relation is the smallest congruence that contains all pairs in $R$. By the Church–Rosser property, which is equivalent to condition 2, two such words can be rewritten to a common word. If both are irreducible, they are equal. By condition 1, a sequence of rewriting steps that is continued as long as a rule applies stops after finitely many steps, and its last word is irreducible. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Book and Otto for the theorem that a finite convergent string rewriting system solves the word problem, compare the statement with it and give the place.

## Depends on

- [Rewriting rules](rule.md)
- [One-step rewriting](step.md)
- [Derivations in a string rewriting system](derives.md)
- [Quotient of the word monoid by defining relations](../../../GroupTheory/semigroups-and-monoids/monoids-presented-by-generators-and-relations/quotient-of-the-word-monoid-by-defining-relations.md)

## Proof depends on

- [The Church–Rosser property is equivalent to confluence](../../../Logic/first-order-logic/term-rewriting/church-rosser-property-and-confluence.md)

## Related topics

- [The word problem of a Thue system](thue-wp.md)
- [Semigroup presentations and the word problem](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Sources

- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993 (not read; unverified).
