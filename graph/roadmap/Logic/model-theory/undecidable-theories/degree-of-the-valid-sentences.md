# The degree of the set of valid first-order sentences in the language of arithmetic

Let $V \subseteq \mathbb{N}$ be the set of the [Gödel numbers](../../../TheoryOfComputation/undecidable-problems/church-s-theorem/code-sentence.md) of the sentences of the [language of arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md), with the symbols $0$, $S$, $+$, $\cdot$ and equality, that are valid, that is, true in every structure for this language and not only in the natural numbers. Let $K \subseteq \mathbb{N}$ be the [halting set](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/halting-set.md).

Then $V$ and $K$ are [many-one reducible](../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducibility/a-computable-transformation-of-inputs.md) to each other: there are computable functions $f, g \colon \mathbb{N} \to \mathbb{N}$ such that, for every $n \in \mathbb{N}$,

$$n \in V \iff f(n) \in K, \qquad n \in K \iff g(n) \in V.$$

In particular, $V$ and $K$ have the same Turing degree.

## Expansion

By the completeness theorem, a sentence is valid exactly when it has a formal proof, so $V$ is recursively enumerable, and every recursively enumerable set is many-one reducible to $K$. For the other direction, write $K$ as the set of all $n$ such that $\varrho(n, s)$ holds for some $s$, with a computable relation $\varrho$, and let $\varphi$ represent $\varrho$ in Robinson's arithmetic $\mathbf{Q}$, which has finitely many axioms. The order symbol of the linked page is defined, so it can be removed: write $\exists z\, (S z + s = t)$, with a new variable $z$, for $s < t$. Let $g(n)$ be the Gödel number of the sentence that says that the conjunction of these axioms implies $\exists s\, \varphi(\overline{n}, s)$. If $n \in K$, then this sentence is provable. If $n \notin K$, then it is false in the natural numbers, where $\mathbf{Q}$ is true. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rogers's book for the set of valid sentences of first-order logic and its degree, compare the statement with it, in particular the language and the kind of reducibility, and give the place.

## Depends on

- [Language of arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Gödel numbers of arithmetic sentences](../../../TheoryOfComputation/undecidable-problems/church-s-theorem/code-sentence.md)
- [Interpreting a first-order language](../first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Halting set](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [Many-one reducibility of predicates](../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducibility/a-computable-transformation-of-inputs.md)
- [Turing degree of a predicate](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [The halting set is recognizable](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md)
- [Computable relations are representable in Q](../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/computable-relations-are-representable-in-q.md)
- [Extension by definition of a relation symbol preserves provability and definability](../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/extension-by-defined-relation-symbol.md)
- [The natural numbers are a model of Q](../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md)
- [Many-one reducibility implies Turing reducibility](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/turing-reducible-of-many-one-reducible.md)

## Sources

- H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (not read; unverified).
- A. Church, "A note on the Entscheidungsproblem", *The Journal of Symbolic Logic* 1 (1936), 40–41 (not read; unverified).
