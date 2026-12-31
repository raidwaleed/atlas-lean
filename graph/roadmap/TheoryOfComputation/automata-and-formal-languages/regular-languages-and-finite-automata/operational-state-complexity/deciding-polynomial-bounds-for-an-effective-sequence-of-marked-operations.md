# Deciding polynomial bounds for an effective sequence of marked operations

For a regular language $L$, let $\mathrm{sc}(L)$ be its minimum complete DFA size. For an $m$-ary operation $f$ preserving regularity, a state complexity upper bound is a function $g:\mathbb N^m\to\mathbb N$ such that

$$\mathrm{sc}\bigl(f(L_1,\ldots,L_m)\bigr)\le g\bigl(\mathrm{sc}(L_1),\ldots,\mathrm{sc}(L_m)\bigr)$$

for every common finite alphabet and every tuple of regular languages over it.

There is an effectively constructible sequence $(C_i)_{i\in\mathbb N}$ of operations of the form

$$C_i(L_1,\ldots,L_{m_i})=B_1\sharp\cdots\sharp B_r,\qquad B_j=\bigcap_{h\in I_j} L_h,$$

where $m_i,r\ge 2$, each $I_j$ is a nonempty subset of $\{1,\ldots,m_i\}$, and $\sharp$ is one fresh separator. Indices may recur in different blocks. An algorithm given $i$ outputs the arity and ordered list of blocks.

For this sequence no algorithm decides, given $i$ and a polynomial $P$ in $m_i$ variables with positive integer coefficients, whether $P$ is a state complexity upper bound for $C_i$. The polynomial is given by a finite list of monomials with positive coefficients and nonnegative integer exponents. Absent monomials have coefficient zero. The index is part of the input. The question concerns a whole family of compositions, even when tight bounds are available for fixed combinations of two basic operations.

## Depends on

- [Deterministic automata on words](../dfa.md): complete deterministic automata with finitely many states.
- [Regular languages](../regular-languages.md): the inputs to the marked operations.
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md): decision on finite encodings.
- [Inputs of Hilbert's tenth problem](../../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md): the list representation of a polynomial.

## Proof depends on

- [Exact state cost of a marked sequence of intersections](exact-state-cost-of-a-marked-sequence-of-intersections.md): the worst-case count for each positive tuple of input sizes, including the sink.
- [Positive arithmetic gates with squarefree negative terms](positive-arithmetic-gates-with-squarefree-negative-terms.md): the monomials that can be represented by single intersection blocks.
- [The halting problem is recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md) and [undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md): a fixed undecidable set of program codes.
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md): recursive enumerability of this set.
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md): a polynomial with the index as parameter and natural-number witnesses.

## Expansion

Separate the construction of the block list from the decision reduction. The extra state in the sharp count distinguishes a positive integer gap from equality.

## Sources

- Arto Salomaa, Kai Salomaa and Taylor J. Smith, [*Descriptional Complexity of Finite Automata – Selected Highlights*](https://doi.org/10.46298/fi.10876), *Fundamenta Informaticae* 191(3–4), 2024, paper 10876 (not read; unverified), for the upper-bound convention and the statement of undecidability.
- Arto Salomaa, Kai Salomaa and Sheng Yu, [*Undecidability of state complexity*](https://doi.org/10.1080/00207160.2012.704994), *International Journal of Computer Mathematics* 90(6), 2013, pp. 1310–1320 (not read; unverified), for the original theorem as attributed in the survey. The abstract (not read; unverified) identifies Hilbert's tenth problem as the starting point.
- The construction of the sequence and the reduction are derived here.
