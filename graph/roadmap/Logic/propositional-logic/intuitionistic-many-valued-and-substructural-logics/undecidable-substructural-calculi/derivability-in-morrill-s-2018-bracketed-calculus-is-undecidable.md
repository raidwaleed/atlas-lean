# Derivability in Morrill's 2018 bracketed calculus with a subexponential is undecidable

Derivability is undecidable in the fragment without additive connectives of Morrill's 2018 calculus with brackets, bracket modalities and a subexponential whose contraction copies a stoup formula into a doubly bracketed island.

**Theorem (Kanovich, Kuznetsov and Scedrov).** The derivability problem for ${!}^{2018}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$, the fragment without additive connectives of [Morrill's 2018 calculus](morrill-s-calculi-with-brackets-and-a.md), is undecidable.

The page assumes that the sequents of ${!}^{2018}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$ are coded by natural numbers through a Gödel numbering under which forming formulas from the variables, $\mathbf 1$, $\cdot$, $\backslash$, $/$, $\langle\rangle$, $[]^{-1}$ and ${!}$, forming bracketed tree terms, stoups (as finite multisets of formulas) and finite sequences of them, and pairing an antecedent with a succedent are computable on codes; the parts of a code are computable from it; and the set of codes is decidable. A set of sequents is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Depends on

- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Derivations of a type-0 grammar match derivability from an internalising meta-formula](type-0-grammar-derivations-and-internalising-meta-formulas.md): the passage from its item 2 to item 1.
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md): a grammar whose language is undecidable.
- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md): an undecidable recursively enumerable language.
- [A binary normal form for unrestricted grammar reachability](relevant-lambek-undecidability/binary-grammar-normal-form.md): an equivalent grammar whose productions have nonempty left sides.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): undecidability carried from the grammar's language to derivability.

## Expansion

A good expansion adds and links pages for Lemma 2 (pp. 42–43), which characterises derivability of the sequents built from the meta-formula of Proposition 9 (p. 42) by rewriting in a type-0 grammar, for the meta-formula of Proposition 8 (pp. 40–41), which internalises every finite set of Lambek formulas in the stoup-free version ${!}^{2018}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}$ of the modified calculus (Section 7, pp. 28–30), and for Propositions 1 and 3 (pp. 30 and 33), which give cut admissibility in that version and carry derivable stoup-free sequents of the original calculus over to it.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9, Theorem 9 (p. 43), with Lemma 2 (pp. 42–43), Propositions 8 and 9 (pp. 40–42) and Theorem 4 (p. 36), and Section 7, Propositions 1 and 3 (pp. 30 and 33). The page adds the coding of sequents, which the source does not fix.
