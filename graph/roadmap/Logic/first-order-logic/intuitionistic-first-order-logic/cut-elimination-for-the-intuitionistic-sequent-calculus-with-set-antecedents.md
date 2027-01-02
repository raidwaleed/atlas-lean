# Cut elimination for the intuitionistic first-order sequent calculus with set antecedents

In the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md), every sequent that has a proof has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md): for every finite set $\Gamma$ of formulas and every formula $\varphi$,

$$
\Gamma \vdash^+_L \varphi \quad\Longrightarrow\quad \Gamma \vdash_L \varphi .
$$

The converse holds because a cut-free proof is a proof. No bound on the size of the cut-free proof is part of the statement.

## Depends on

- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

None.

## Expansion

A source check compares the statement with the cited theorem. A proof proceeds by induction on the cut formula and on the heights of the two premises of a topmost cut, after showing that weakening of antecedents and substitution of terms for free variables preserve cut-free provability.

## Related topics

- [Cut elimination for the intuitionistic sequent calculus LJ](../../proof-theory/cut-elimination-for-the-intuitionistic-sequent-calculus.md): Gentzen's calculus with list antecedents, structural rules and possibly empty succedents.

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Section 9.3, Theorem 9.3.1, p. 147 (not read; unverified); the propositional case is proved in Section 7.6 of the notes (not read; unverified).
- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, on sequent calculi and cut elimination, not read for this page.
