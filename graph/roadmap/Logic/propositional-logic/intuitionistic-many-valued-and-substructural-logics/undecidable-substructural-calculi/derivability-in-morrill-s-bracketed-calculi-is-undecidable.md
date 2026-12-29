# Derivability in Morrill's bracketed calculi with a subexponential is undecidable

Both of Morrill's categorial calculi that combine brackets with a subexponential and bracket-aware contraction have an undecidable derivability problem, already in their fragments without additive connectives.

**Theorem (Kanovich, Kuznetsov and Scedrov).** For the [calculi of Morrill](morrill-s-calculi-with-brackets-and-a.md):

1. the set of sequents derivable in ${!}^{2015}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$ is undecidable;
2. the set of sequents derivable in ${!}^{2018}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$ is undecidable.

The page assumes that the sequents of the two calculi are coded by natural numbers through a Gödel numbering under which forming formulas from the variables, $\mathbf 1$, $\cdot$, $\backslash$, $/$, $\langle\rangle$, $[]^{-1}$ and ${!}$, forming bracketed tree terms, stoups (as finite multisets of formulas) and finite sequences of them, and pairing an antecedent with a succedent are computable on codes; the parts of a code are computable from it; and the set of codes is decidable. A set of sequents is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Remarks

The source's claims beyond the statement above. Derivability is also undecidable in the versions ${!}^{2015}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ and ${!}^{2018}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ with additive connectives and in Morrill's larger systems, in which these fragments are conservative (Section 3, p. 9; Section 9, p. 34). The source proves the same for the modified versions of the two calculi that admit cut elimination (Theorems 6 and 7, p. 41), and for one-division fragments of several of them (Section 11).

## Depends on

- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Derivability in Morrill's 2015 bracketed calculus with a subexponential is undecidable](derivability-in-morrill-s-2015-bracketed-calculus-is-undecidable.md): item 1.
- [Derivability in Morrill's 2018 bracketed calculus with a subexponential is undecidable](derivability-in-morrill-s-2018-bracketed-calculus-is-undecidable.md): item 2.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 3 (p. 9), Section 9, Theorems 6–9 (pp. 41–43), and Section 11. The page adds the coding of sequents, which the source does not fix.
