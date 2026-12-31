# Soundness and completeness of an axiom system for linear temporal logic with next and until

Consider the [formulas of linear temporal logic](formula.md) over a set of atoms, built from the atoms and $\top$ with $\neg$, $\wedge$, $\mathbf X$ (next) and $\mathbf U$ (until), and let $\vee$, $\to$ and $\leftrightarrow$ be the usual abbreviations. The axioms are all formulas that are classical tautologies when their atoms and their subformulas of the forms $\mathbf X \alpha$ and $\alpha \mathbin{\mathbf U} \beta$ are read as propositional letters, and all formulas of the forms

$$
\mathbf X \varphi \wedge \mathbf X(\varphi \to \psi) \to \mathbf X \psi, \qquad \mathbf X \neg\varphi \leftrightarrow \neg \mathbf X \varphi, \qquad \varphi \mathbin{\mathbf U} \psi \leftrightarrow \psi \vee \bigl(\varphi \wedge \mathbf X(\varphi \mathbin{\mathbf U} \psi)\bigr).
$$

The rules are:

- from $\varphi$ and $\varphi \to \psi$ infer $\psi$;
- from $\varphi$ infer $\mathbf X \varphi$;
- from $\chi \to \neg\psi \wedge \mathbf X \chi$ infer $\chi \to \neg(\varphi \mathbin{\mathbf U} \psi)$, for every formula $\varphi$.

Then a formula is derivable from the axioms by the rules if and only if every infinite word $w_0 w_1 w_2 \cdots$ of sets of atoms [satisfies](satisfies.md) it, where an atom is true at a letter if it belongs to it. Here a word satisfies $\varphi \mathbin{\mathbf U} \psi$ if, for some $k \ge 0$, the suffix from position $k$ satisfies $\psi$ and the suffixes from all positions $j < k$ satisfy $\varphi$.

## Expansion

Suppose that $\neg\varphi$ is not derivable, and let $\mathrm{Cl}$ be the finite set of the subformulas of $\varphi$, the formulas $\mathbf X(\alpha \mathbin{\mathbf U} \beta)$ for the subformulas $\alpha \mathbin{\mathbf U} \beta$, and the negations of all these. The states are the maximal consistent subsets of $\mathrm{Cl}$, and there is a step from $s$ to $t$ if the conjunction of $s$ and $\mathbf X$ of the conjunction of $t$ are consistent together. Every state has a step to some state. If $\alpha \mathbin{\mathbf U} \beta \in s$, then some path from $s$ reaches a state that contains $\beta$: otherwise the last rule, with the disjunction of the conjunctions of all states reachable from $s$ as $\chi$, would show that $s$ is inconsistent. So from a state that contains $\varphi$, by serving the finitely many until formulas in turn, one gets an infinite path on which every until formula that occurs is fulfilled, and the atoms of the states along it form a word that satisfies $\varphi$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Fagin, Halpern, Moses and Vardi for the axiom system for linear time with next and until and its completeness, compare the axioms, the rules and the statement with it and give the place.

## Depends on

- [Formulas of linear temporal logic](formula.md)
- [Satisfaction of LTL formulas on ω-words](satisfies.md)

## Proof depends on

- [Next is self-dual](not-next.md)
- [Expansion law for until](until-expansion.md), for the soundness of the third axiom

## Sources

- R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, MIT Press, 1995 (not read; unverified).
- D. Gabbay, A. Pnueli, S. Shelah and J. Stavi, "On the temporal analysis of fairness", in *Proceedings of the 7th ACM Symposium on Principles of Programming Languages* (1980), 163–173, [doi:10.1145/567446.567462](https://doi.org/10.1145/567446.567462) (not read; unverified).
