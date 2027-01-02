# Nonemptiness of one-way alternating one-register automata on finite data words is decidable but not primitive recursive

Whether a one-way alternating automaton with one register accepts some finite data word is decidable, but no algorithm decides it within a primitive recursive bound, already for universal automata.

**Theorem (Demri and Lazić).** For [one-way alternating automata with one register](one-way-alternating-one-register-automata.md) (1ARA$_1$), consider the problem whether $L_{<\omega}(\mathcal A)\neq\emptyset$, that is, whether $\mathcal A$ accepts at least one finite data word.

1. The problem is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Theorem 4.4).
2. It is not primitive recursive, and this holds already for universal automata, those whose transition formulae contain no disjunction (Theorem 5.2): no algorithm decides it, even for universal automata, in time bounded by a primitive recursive function of the size of $\mathcal A$.

## Depends on

- [One-way alternating automata with one register on data words](one-way-alternating-one-register-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Over finite data words, it is decidable whether the language of a one-way nondeterministic register automaton, with any number of registers, is contained in the language of one with a single register (Kaminski and Francez 1994, Appendix A, as cited by Demri and Lazić, Section 4, before Theorem 4.4). In particular, nonemptiness over finite data words is decidable for universal 1ARA$_1$, since the complement of the language of such an automaton is the language of a nondeterministic 1ARA$_1$ (Theorem 2.7).

The same bounds hold for satisfiability of LTL with the freeze quantifier and one register over finite data words, which [Freeze LTL with past or a second register is Σ¹₁-complete on data words](../../../../Logic/temporal-logic/temporal-logics-on-data-words/freeze-ltl-with-past-or-two-registers.md) records beside its main result. Over data $\omega$-words the problem is [undecidable](nonemptiness-of-alternating-one-register-automata-on-data-omega-words.md).

## Expansion

Both bounds go through counter automata with incrementing errors, whose counters may increase spontaneously at any time; the source shows (Theorem 2.9(b)) that their nonemptiness over finite words is decidable and not primitive recursive, since reversing the transitions reduces it, in logarithmic space in both directions, to reachability for lossy counter machines, which Mayr showed decidable and Schnoebelen not primitive recursive. For decidability, the proof of Theorem 4.4 computes from $\mathcal A$ an incrementing counter automaton accepting the letter sequences of the finite data words that $\mathcal A$ accepts, through one-player games on sets of states and a counting abstraction of those sets. For the lower bound, the proof of Theorem 5.2 computes in logarithmic space, from an incrementing counter automaton, a universal 1ARA$_1$ whose accepted finite data words encode its accepting runs (conditions (1)–(7)). A good expansion adds pages for incrementing counter automata, for their nonemptiness over finite words and for the two translations, and links the existing pages on lossy counter machines.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used: Theorem 2.9(b) on incrementing counter automata, Theorem 4.4 with its proof, and Theorem 5.2 with its proof.
