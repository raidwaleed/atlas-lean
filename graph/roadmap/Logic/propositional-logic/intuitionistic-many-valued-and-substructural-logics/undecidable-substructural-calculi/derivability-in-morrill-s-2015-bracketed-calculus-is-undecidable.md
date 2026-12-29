# Derivability in Morrill's 2015 bracketed calculus with a subexponential is undecidable

Derivability is undecidable in the fragment without additive connectives of Morrill's 2015 calculus with brackets, bracket modalities and a subexponential whose contraction copies stoup formulas into bracketed islands.

**Theorem (Kanovich, Kuznetsov and Scedrov).** The derivability problem for ${!}^{2015}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$, the fragment without additive connectives of [Morrill's 2015 calculus](morrill-s-calculi-with-brackets-and-a.md), is undecidable.

The page assumes that the sequents of ${!}^{2015}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$ are coded by natural numbers through a Gödel numbering under which forming formulas from the variables, $\mathbf 1$, $\cdot$, $\backslash$, $/$, $\langle\rangle$, $[]^{-1}$ and ${!}$, forming bracketed tree terms, stoups (as finite multisets of formulas) and finite sequences of them, and pairing an antecedent with a succedent are computable on codes; the parts of a code are computable from it; and the set of codes is decidable. A set of sequents is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Depends on

- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Calculi that internalise finite sets of Lambek formulas have undecidable derivability](calculi-internalising-finite-sets-of-lambek-formulas-are-undecidable.md): the generic theorem, applied to the sequents without stoups through the transfer named in the Expansion.

## Expansion

A good expansion adds and links pages for the meta-formula of Proposition 7 (pp. 39–40), which internalises every finite set of Lambek formulas in the stoup-free version ${!}^{2015}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}$ of the modified calculus (Section 7, pp. 28–30), for the $\pi_q$-soundness of that version (Proposition 4, p. 34), and for the use of both for the original calculus with stoups (the paragraph before Theorem 8, p. 41).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9, Theorem 8 (p. 41) and Proposition 7 (pp. 39–40), and Section 8, Proposition 4 (p. 34). The page adds the coding of sequents, which the source does not fix.
