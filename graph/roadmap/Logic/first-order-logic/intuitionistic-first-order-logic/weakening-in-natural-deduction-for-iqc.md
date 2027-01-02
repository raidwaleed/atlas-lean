# Weakening in natural deduction for intuitionistic first-order logic

Use [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md), with contexts finite sets of formulas and formulas identified up to renaming of bound variables, and assume that the set of variables is infinite. For all finite sets $\Gamma$ and $\Delta$ of formulas and every formula $\varphi$,

$$
\Gamma \vdash \varphi \quad\Longrightarrow\quad \Gamma \cup \Delta \vdash \varphi .
$$

In particular $\Gamma \vdash \varphi$ implies $\Gamma, \psi \vdash \varphi$ for every formula $\psi$, even when a variable free in $\psi$ is the eigenvariable of a (∀I) or (∃E) step of the given derivation.

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Expansion

Prove by induction on derivations, together with closure of derivability under substituting a term for a free variable in the context and the conclusion, renaming the eigenvariable of each (∀I) and (∃E) step to a variable free in none of the formulas involved.

## Related topics

- [Weakening](../first-order-natural-deduction/mono.md): the same property for a classical natural deduction calculus with list contexts and equality.

## Sources

The statement and its proof are derived here.

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Lemma 2.2.7, p. 28 (not read; unverified), for weakening in propositional natural deduction.
