# Valid sentences of full second-order logic

Extend the [language of arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md), with the symbols $0$, $S$, $+$, $\cdot$ and equality, by variables $X, Y, \dots$ for sets of elements, by the atomic formulas $X(t)$ for terms $t$, read as the statement that $t$ belongs to $X$, and by the quantifiers $\forall X$ and $\exists X$. A sentence of this language is *valid* if it is true in every structure with a nonempty domain that interprets $0$, $S$, $+$ and $\cdot$, where the quantifiers over sets range over all subsets of the domain (full semantics). Fix a coding of the sentences by natural numbers such that one can compute the code from the sentence, decide whether a number is a code, and compute the sentence from its code.

Then the set of the codes of the valid sentences is not [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md).

## Expansion

Let $P$ be the conjunction of the usual equations for $+$ and $\cdot$, of the sentences that say that $S$ is injective and that $0$ is not a value of $S$, and of the induction axiom for all sets $X$. Every structure in which $P$ is true under full semantics is isomorphic to the natural numbers. So a first-order sentence $\sigma$ of the language of arithmetic is true in the natural numbers if and only if $P \to \sigma$ is valid. If the valid sentences were recursively enumerable, then so would be the first-order sentences that are true in the natural numbers. As exactly one of $\sigma$ and $\neg \sigma$ is true, one could then decide whether $\sigma$ is true. With $S 0$ in place of $1$ this would also decide the sentences in the language of rings that are true in the natural numbers, and that is impossible. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Shapiro's book for the theorem that second-order logic with full semantics has no effective complete deductive system, compare the statement with it, in particular the language, and give the place.

## Depends on

- [Language of arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Interpreting a first-order language](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Henkin semantics for second-order logic](../../type-theoretic-foundations/henkin-semantics-for-second-order-logic.md)
- [Recursively enumerable predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md)

## Proof depends on

- [Robinson's arithmetic Q](../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)
- [The natural numbers are a model of Q](../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md)
- [Every Peano system is isomorphic to the natural numbers with zero and successor](../../first-order-logic/fragments-of-set-theory/peano-system-isomorphism.md)
- [The first-order theory of the natural numbers in the language of rings is undecidable](../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/theory-of-the-natural-numbers-is-undecidable.md)
- [Recognizability transfers down many-one reductions](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/of-many-one-reducible.md)
- [A predicate is computable iff it and its negation are recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-iff-c-e-and-co-c-e.md)

## Sources

- S. Shapiro, *Foundations without Foundationalism: A Case for Second-order Logic*, Oxford University Press, 1991 (not read; unverified).
- J. Väänänen, *Second-order and higher-order logic*, Stanford Encyclopedia of Philosophy, [plato.stanford.edu](https://plato.stanford.edu/entries/logic-higher-order/) (not read; unverified).
