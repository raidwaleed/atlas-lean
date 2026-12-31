# The Turing degree of true first-order arithmetic

Let $\mathrm{TA} \subseteq \mathbb{N}$ be the set of the [Gödel numbers](../../../TheoryOfComputation/undecidable-problems/church-s-theorem/code-sentence.md) of the sentences of the [language of arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md), with the symbols $0$, $S$, $+$, $\cdot$ and equality, that are true in the standard structure $\mathbb{N} = \{0, 1, 2, \dots\}$. For $P \subseteq \mathbb{N}$ let $P'$ be the [Turing jump](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md) of $P$. Put $\emptyset^{(0)} = \emptyset$ and $\emptyset^{(n+1)} = (\emptyset^{(n)})'$ for $n \ge 0$, and let

$$\emptyset^{(\omega)} = \{ \langle n, x \rangle : n, x \in \mathbb{N},\ x \in \emptyset^{(n)} \}$$

be the effective join of these sets, where $\langle \cdot, \cdot \rangle \colon \mathbb{N}^2 \to \mathbb{N}$ is a fixed computable bijection.

Then $\mathrm{TA}$ and $\emptyset^{(\omega)}$ are [Turing equivalent](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-equivalent-pred.md), that is, each is computable with the other as an oracle.

## Expansion

One computes from $n$ a formula $\theta_n(x)$ that defines $\emptyset^{(n)}$ in $\mathbb{N}$: the formula $\theta_{n+1}(x)$ says that there is a halting computation of the oracle program with number $x$ on the input $x$, whose finitely many oracle answers agree with $\theta_n$. Where the order symbol occurs, it is replaced by its definition. So a question about $\emptyset^{(\omega)}$ becomes a question about the truth of one sentence. Conversely, one computes from $n$ an oracle program that decides, with the oracle $\emptyset^{(n)}$, the truth of formulas with at most $n$ quantifiers at given values of the variables. For one quantifier more, the truth of $\exists x\, \psi$ is the halting of a search through all values of $x$ that uses the program for $n$, and this is a question about $\emptyset^{(n+1)}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rogers's book for the degree of the set of true sentences of elementary arithmetic, compare the statement with it, in particular the definition of the join of the finite jumps and the kind of reducibility, and give the place.

## Depends on

- [Language of arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Gödel numbers of arithmetic sentences](../../../TheoryOfComputation/undecidable-problems/church-s-theorem/code-sentence.md)
- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [The Turing jump](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)
- [Turing equivalence of predicates](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-equivalent-pred.md)

## Proof depends on

- [Computable relations are definable in the standard model of arithmetic](../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/computable-relations-are-definable-in-the-standard-model.md)
- [Extension by definition of a relation symbol preserves provability and definability](../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/extension-by-defined-relation-symbol.md)
- [Many-one reducibility implies Turing reducibility](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/turing-reducible-of-many-one-reducible.md)

## Sources

- H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (not read; unverified).
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987 (not read; unverified).
