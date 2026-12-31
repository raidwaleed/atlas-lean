# Glivenko's theorem for propositional logic

Let $\vdash$ be derivability in [natural deduction for intuitionistic propositional logic](natural-deduction-for-intuitionistic-propositional-logic.md), for formulas built from propositional variables and $\bot$ with $\wedge$, $\vee$ and $\to$, where $\neg \varphi$ stands for $\varphi \to \bot$. For a set $\Gamma$ of formulas and a formula $\varphi$, write $\Gamma \vdash_c \varphi$ if $\varphi$ is derivable in classical propositional logic, that is, if

$$\Gamma \cup \{\neg\neg\psi \to \psi : \psi \text{ a formula}\} \vdash \varphi.$$

Then, for every set $\Gamma$ of formulas and every formula $\varphi$,

$$\Gamma \vdash_c \varphi \quad \text{if and only if} \quad \Gamma \vdash \neg\neg\varphi.$$

In particular, $\varphi$ is a theorem of classical propositional logic if and only if $\neg\neg\varphi$ is a theorem of intuitionistic propositional logic.

## Expansion

If $\Gamma \vdash \neg\neg\varphi$, then the formula $\neg\neg\varphi \to \varphi$ gives $\Gamma \vdash_c \varphi$. Conversely, a classical derivation of $\varphi$ from $\Gamma$ uses only finitely many formulas $\chi_1, \dots, \chi_m$ of the form $\neg\neg\psi \to \psi$. From $\Gamma, \chi_1, \dots, \chi_m \vdash \varphi$ one obtains $\Gamma, \neg\neg\chi_1, \dots, \neg\neg\chi_m \vdash \neg\neg\varphi$, by assuming $\neg\varphi$ and refuting the formulas $\chi_i$ one after the other. The formula $\neg\neg(\neg\neg\psi \to \psi)$ is an intuitionistic theorem for every $\psi$, so $\Gamma \vdash \neg\neg\varphi$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Glivenko's article for the theorem on double negations of classical theorems, compare the statement with it, in particular whether it allows a set of assumptions, and give the place.

## Depends on

- [Natural deduction for intuitionistic propositional logic](natural-deduction-for-intuitionistic-propositional-logic.md)
- [Classical propositional logic](../../propositional-natural-deduction/propositions-and-theories/cpl.md)

## Proof depends on

None.

## Sources

- V. Glivenko, "Sur quelques points de la logique de M. Brouwer", *Bulletin de la Classe des Sciences, Académie Royale de Belgique* 15 (1929), 183–188 (not read; unverified).
- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Studies in Logic and the Foundations of Mathematics 149, Elsevier, 2006 (not read; unverified).
