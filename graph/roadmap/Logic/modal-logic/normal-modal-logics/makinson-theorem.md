# Makinson's theorem on the two maximal consistent normal modal logics

Fix a set of atoms, and consider the [modal formulas](../kripke-semantics/formula.md) over it, built from the atoms and $\bot$ with $\to$ and $\Box$; $\neg \varphi$ stands for $\varphi \to \bot$. A *normal modal logic* is a set $L$ of these formulas that

- contains every propositional tautology, that is, every formula that is true under all assignments of truth values to the atoms and to the formulas $\Box \varphi$, with $\bot$ false and $\to$ read as the material conditional;
- contains $\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$ for all formulas $\varphi$ and $\psi$;
- is closed under modus ponens, under necessitation (if $\varphi \in L$, then $\Box \varphi \in L$) and under uniform substitution of formulas for atoms.

It is *consistent* if $\bot \notin L$.

Let $\mathrm{Triv}$ be the set of formulas that [hold](../kripke-semantics/satisfies.md), for every valuation, at the world of the [Kripke frame](../kripke-semantics/kripke-model.md) with exactly one world, which is related to itself. Let $\mathrm{Ver}$ be the set of formulas that hold, for every valuation, at the world of the Kripke frame with exactly one world, which is not related to itself.

Then $\mathrm{Triv}$ and $\mathrm{Ver}$ are consistent normal modal logics, neither contained in the other, and every consistent normal modal logic is contained in $\mathrm{Triv}$ or in $\mathrm{Ver}$. Hence $\mathrm{Triv}$ and $\mathrm{Ver}$ are exactly the maximal elements, for inclusion, of the set of consistent normal modal logics.

## Expansion

Let $L$ be a consistent normal modal logic. If $\neg \Box \bot \in L$, then by induction $L$ contains each formula without atoms that is true at the related world, and the negation of each one that is false there. If $\neg \Box \bot \notin L$, use the world that is not related to itself, and show by induction that $L$ contains $\Box \bot \to \varphi$ for each formula $\varphi$ without atoms that is true at it, and $\Box \bot \to \neg \varphi$ for each one that is false at it. The formula $\Box \bot$ is in $\mathrm{Ver}$ and not in $\mathrm{Triv}$, and $\neg \Box \bot$ is in $\mathrm{Triv}$ and not in $\mathrm{Ver}$. In both cases, a formula of $L$ that fails under some valuation at the world in question has a substitution instance without atoms that fails there too, obtained by putting $\bot \to \bot$ for the true atoms and $\bot$ for the false ones, and this leads to a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Makinson's article for the theorem on the two maximal consistent normal modal logics, compare the statement with it and give the place.

## Depends on

- [Modal formulas](../kripke-semantics/formula.md)
- [Negation of modal formulas](../kripke-semantics/neg.md)
- [Axiom K](../kripke-semantics/axiom-k.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Satisfaction in a Kripke model](../kripke-semantics/satisfies.md)

## Proof depends on

None.

## Sources

- D. Makinson, "Some embedding theorems for modal logic", *Notre Dame Journal of Formal Logic* 12 (1971), 252–254 (not read; unverified).
