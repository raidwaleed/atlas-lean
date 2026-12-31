# MSO satisfiability over finite orderings with addition and multiplication is undecidable

For $q\ge1$ let $\mathcal N_q=([0,q),<,A_q,M_q)$, where $[0,q)=\{0,\dots,q-1\}$ carries its usual order and $A_q$, $M_q$ are the graphs of addition and multiplication restricted to $[0,q)$:

$$
A_q=\{(x,y,z)\in[0,q)^3:x+y=z\},\qquad M_q=\{(x,y,z)\in[0,q)^3:xy=z\}.
$$

Monadic second-order (MSO) sentences over the signature $\{<,A,M\}$, with $A$ and $M$ ternary, are built as in [monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md), with first-order variables for elements and set variables for subsets of the domain. On a finite domain every subset is finite, so MSO and weak MSO coincide.

**Theorem.** The set of MSO sentences over $\{<,A,M\}$ that hold in $\mathcal N_q$ for at least one $q\ge1$ is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The same holds for sentences that use a single set quantifier.

## Depends on

- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Trakhtenbrot's theorem on finite satisfiability](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/trakhtenbrot-finite-validity.md), for one binary relation symbol
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The reduction from finite satisfiability with one binary relation is derived here. A good expansion compares the statement with Bès, Proposition 4.2, with an exact locator for its citation to Trakhtenbrot.

## Sources

The reduction is derived here; the proof is in the commit message.

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013, Proposition 4.2 (not read; unverified).
