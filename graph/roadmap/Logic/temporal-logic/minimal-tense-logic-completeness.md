# The minimal tense logic is sound and complete for all Kripke frames

Let $\mathsf K_t$ be the least [tense logic](../modal-logic/undecidable-modal-logics/normal-extensions-of-transitive-tense-logic.md), with a future diamond $\Diamond$, a past diamond $\blacklozenge$ and the boxes $\Box = \neg \Diamond \neg$ and $\blacksquare = \neg \blacklozenge \neg$. That is, $\mathsf K_t$ is the least set of tense formulas that contains the classical tautologies and, for all formulas $\varphi$ and $\psi$, the formulas

$$
\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi), \qquad \blacksquare(\varphi \to \psi) \to (\blacksquare\varphi \to \blacksquare\psi),
$$

$$
\Diamond\varphi \leftrightarrow \neg\Box\neg\varphi, \qquad \blacklozenge\varphi \leftrightarrow \neg\blacksquare\neg\varphi, \qquad \varphi \to \Box\blacklozenge\varphi, \qquad \varphi \to \blacksquare\Diamond\varphi,
$$

and is closed under modus ponens, under the rules from $\varphi$ to $\Box\varphi$ and from $\varphi$ to $\blacksquare\varphi$, and under uniform substitution.

A *Kripke frame* is a nonempty set $W$ with a binary relation $R$ on $W$. Given a set of points for each propositional variable, truth at the points of $W$ is defined as usual for the variables, $\bot$, $\neg$ and $\vee$; $\Diamond\varphi$ is true at $u$ if $\varphi$ is true at some $v$ with $u R v$, and $\blacklozenge\varphi$ is true at $u$ if $\varphi$ is true at some $v$ with $v R u$. A formula is *valid* in the frame if it is true at every point for every choice of these sets.

Then a tense formula belongs to $\mathsf K_t$ if and only if it is valid in every Kripke frame.

## Expansion

Soundness is checked for each axiom and each rule. For completeness, take the maximal $\mathsf K_t$-consistent sets of formulas as points, and let $u R v$ if every $\varphi$ with $\Box\varphi \in u$ is in $v$. The axioms $\varphi \to \Box\blacklozenge\varphi$ and $\varphi \to \blacksquare\Diamond\varphi$ show that $u R v$ holds exactly when every $\varphi$ with $\blacksquare\varphi \in v$ is in $u$, so one relation serves both diamonds. If each variable is true at the points that contain it, then by induction every formula is true at exactly the points that contain it. By Lindenbaum's lemma, a formula outside $\mathsf K_t$ is missing from some point. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Burgess's article for the completeness theorem for the minimal tense logic, compare the statement and the axioms with it and give the place.

## Depends on

- [Normal extensions of a tense logic](../modal-logic/undecidable-modal-logics/normal-extensions-of-transitive-tense-logic.md)

## Proof depends on

None.

## Sources

- J. P. Burgess, "Basic tense logic", in D. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, Volume II, Reidel, 1984 (not read; unverified).
