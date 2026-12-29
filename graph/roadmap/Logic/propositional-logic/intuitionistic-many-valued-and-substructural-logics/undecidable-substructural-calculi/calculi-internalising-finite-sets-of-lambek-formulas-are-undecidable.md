# Calculi that internalise finite sets of Lambek formulas have undecidable derivability

A bracketed calculus that projects soundly into the Lambek calculus extended by an exponential, has the product rules and the left rule for right division, and internalises every finite set of Lambek formulas has an undecidable derivability problem.

**Theorem (Kanovich, Kuznetsov and Scedrov).** Let $s$ and $q$ be the designated variables and ${!}\mathbf{L}^{*}$ the calculus of the page on [internalisation of finite sets of Lambek formulas](internalisation-of-finite-sets-of-lambek-formulas.md). Let $\mathcal L$ be a calculus whose sequents are the sequents of [Morrill's calculi](morrill-s-calculi-with-brackets-and-a.md) with no stoups and no additive connectives, which is $\pi_q$-sound in ${!}\mathbf{L}^{*}$, internalises finite sets of Lambek formulas, derives the sequent $p \to p$ for every variable $p$, and admits the rules

$$
\frac{\Xi(\Delta_1, A, B, \Delta_2) \to D}{\Xi(\Delta_1, A \cdot B, \Delta_2) \to D}, \qquad \frac{\Delta \to A \quad \Gamma \to B}{\Delta, \Gamma \to A \cdot B}, \qquad \frac{\Gamma \to B \quad \Xi(\Delta_1, C, \Delta_2) \to D}{\Xi(\Delta_1, C / B, \Gamma, \Delta_2) \to D}.
$$

Then the set of sequents derivable in $\mathcal L$ is undecidable.

The page assumes that the sequents of $\mathcal L$ are coded by natural numbers through a Gödel numbering under which forming formulas from the variables, $\mathbf 1$, $\cdot$, $\backslash$, $/$, $\langle\rangle$, $[]^{-1}$ and ${!}$, forming bracketed tree terms and finite sequences of them, and pairing an antecedent with a succedent are computable on codes; the parts of a code are computable from it; and the set of codes is decidable. A set of sequents is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Depends on

- [Internalisation of finite sets of Lambek formulas](internalisation-of-finite-sets-of-lambek-formulas.md)
- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Derivations of a type-0 grammar match derivability from an internalising meta-formula](type-0-grammar-derivations-and-internalising-meta-formulas.md): the equivalence of its items 1 and 2.
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md): a grammar whose language is undecidable.
- [A binary normal form for unrestricted grammar reachability](relevant-lambek-undecidability/binary-grammar-normal-form.md): an equivalent grammar whose productions have nonempty left sides.
- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md): an undecidable recursively enumerable language.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): undecidability carried from the grammar's language to derivability.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9, Theorem 4 (p. 36) and Theorem 5 (p. 38). The page adds the coding of sequents, which the source does not fix, and the hypothesis that $\mathcal L$ derives $p \to p$ for every variable $p$, which the source's proof of Lemma 1 uses (p. 37) and the statement of Theorem 5 leaves implicit.
