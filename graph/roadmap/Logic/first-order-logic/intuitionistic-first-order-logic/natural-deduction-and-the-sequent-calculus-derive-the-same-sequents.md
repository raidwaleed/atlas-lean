# Natural deduction and the intuitionistic sequent calculus derive the same sequents

For every finite set $\Gamma$ of formulas and every formula $\varphi$, possibly with free variables, $\Gamma \vdash \varphi$ in [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $\Gamma \vdash_L \varphi$, that is, the sequent $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md) in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)
- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998, with their page numbers: Section 9.3, p. 149 (Theorem 9.3.6: natural deduction, the sequent calculus and a Hilbert-style system derive the same $\Gamma \vdash \varphi$, whose proof the source omits), with the notation $\vdash_L$ of Definition 7.2.1, p. 109, carried over to first-order logic on p. 146.

## Proof depends on

- [Weakening in natural deduction for intuitionistic first-order logic](weakening-in-natural-deduction-for-iqc.md), for the left rules of the sequent calculus
- [Cut elimination for the intuitionistic first-order sequent calculus with set antecedents](cut-elimination-for-the-intuitionistic-sequent-calculus-with-set-antecedents.md), to remove the cuts that simulate the elimination rules

## Expansion

The proof follows the printed proof of the propositional equivalence with (Cut) in the notes (Proposition 7.2.2, pp. 110–112): (Cut) with the left rules simulates the elimination rules, and weakening of natural deduction gives the left rules. Both steps are stated as pages. The cut-elimination step rests on a cited statement that awaits a source check or a proof, so the page stays not ready until that step is settled.

These are the two proof prerequisites, neither of which the notes prove for first-order logic:

- the notes state and prove weakening for propositional natural deduction only (Lemma 2.2.7, p. 28);
- cut elimination: every sequent with a proof has a cut-free proof (Theorem 9.3.1, p. 147, stated without proof; the notes prove the propositional case in Section 7.6).
