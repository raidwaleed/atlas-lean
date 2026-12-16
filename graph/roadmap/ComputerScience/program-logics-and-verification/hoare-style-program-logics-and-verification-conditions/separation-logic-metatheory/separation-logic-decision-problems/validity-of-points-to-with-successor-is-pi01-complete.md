# Validity in separation logic with points-to, zero and successor is Π⁰₁-complete

Use the standard interpretation of $\mathrm{SL}_{\mathbb N}$, with natural numbers as addresses and values, the usual zero and successor, and heaps that are finite partial functions from $\mathbb N$ to $\mathbb N$. The intuitionistic points-to atom tests the contents of one cell without requiring that the heap consist only of that cell. The language has neither separating conjunction nor magic wand.

Fix an effective coding of formulas by natural numbers, with decidable well-formedness. Let $V$ be the set of codes of formulas $A$ for which $\sigma,h\models A$ for every assignment $\sigma$ and every finite heap $h$, including the empty heap. Malformed codes are not in $V$. Then $V$ is $\Pi^0_1$-complete under computable many-one reductions: $V$ belongs to $\Pi^0_1$, and for every $\Pi^0_1$ set $S\subseteq\mathbb N$ there is a total computable function $f:\mathbb N\to\mathbb N$ with $n\in S$ if and only if $f(n)\in V$.

## Proof sketch

For membership, code a heap by a finite list of distinct addresses and their stored values, and code an assignment by its values on the finitely many free variables of the input formula. Pairing and sequence coding turn both into natural numbers in a computable way (proof of Proposition 7.9, p. 22:27). Both code checks are decidable, and every heap and every relevant assignment have such codes. On well-formed inputs, a decidable predicate accepts a candidate pair of codes if the pair is malformed or the formula holds in the decoded assignment and heap. Validity is the universal quantification of this predicate over all pair codes, together with the decidable check that the input codes a formula.

For hardness, first use the $\Pi^0_1$-completeness of truth of arithmetic sentences with one leading universal quantifier and a bounded matrix. Then translate each such sentence $A$ to $A^{\square\circ}$. The translation is effective and preserves truth in the standard model exactly as validity over all finite heaps. These two reductions compose. In particular, validity is undecidable.

The source states the translation for the $\Pi^0_1$ formulas of [Peano arithmetic](../../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md), read in the standard model. $\mathrm{SL}_{\mathbb N}$ has no symbols for addition, multiplication or order, so $A^{\square\circ}$ looks these up in a table kept in the heap and is guarded by a condition on that table. [The heap-table translation preserves Π⁰₁ arithmetic truth](heap-table-translation-preserves-pi01-truth.md) gives the table, the condition and the clauses of the translation.

Undecidability also follows directly from the halting problem (proof of Corollary 5.5, p. 22:21). That a code $c$ does not [halt](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md) on an input $n$ is a $\Pi^0_1$ arithmetic predicate of $c$ and $n$. So the translation turns a decision procedure for $V$ into one for halting, but [halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md).

## Depends on

- [Separation logic with points-to, zero and successor](points-to-zero-successor-fragment.md)
- [The arithmetical class Πₙ](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Model checking for separation logic with points-to, zero and successor is decidable](points-to-successor-model-checking-is-decidable.md)
- [The heap-table translation preserves Π⁰₁ arithmetic truth](heap-table-translation-preserves-pi01-truth.md)
- [Truth of Π⁰₁ arithmetic sentences is Π⁰₁-complete](true-pi01-arithmetic-is-pi01-complete.md)
- [Peano arithmetic](../../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Halting of a code on an input](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Remarks

The source's claims beyond the statement above. The source gives a second proof that validity is undecidable, from Trakhtenbrot's theorem on validity in all finite structures ([Trakhtenbrot's theorem on finite satisfiability](../../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/trakhtenbrot-finite-validity.md)).

## Expansion

- Find a source for the computability of the translation $A\mapsto A^{\square\circ}$.

## Sources

- Sohei Ito and Makoto Tatsuta, *Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic*, Logical Methods in Computer Science 22(2), Article 22, 2026, pp. 22:1–22:30, <https://doi.org/10.46298/lmcs-22(2:22)2026>; read as [arXiv:2507.00465v4](https://arxiv.org/pdf/2507.00465v4.pdf) (published LMCS overlay PDF SHA-256 `93f8c1332e32bc1ead0e539cf03dfb566138a6f818415a707acb230bdc3221c5`; record page <https://arxiv.org/abs/2507.00465v4>). Section 3 gives the standard interpretation; Propositions 7.1 and 7.9 give hardness and membership; Theorem 7.10 states completeness. Page numbers: Definition 4.2, pp. 22:5–22:6; Definition 4.4, p. 22:9; Definition 5.2, Theorem 5.4 and Corollary 5.5, p. 22:21; Propositions 7.1, 7.8 and 7.9 and Theorem 7.10, pp. 22:24–22:27.
