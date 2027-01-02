# Truth in second-order arithmetic reduces to model checking asynchronous HyperLTL with a universal trajectory

Let $\mathcal T_0$ be a finite transition system whose traces are exactly the traces over $\{\#, \dagger\}$ and the traces over $\{\$, \dagger\}$ along each of which $\dagger$ alternates. There is a polynomial-time translation mapping each sentence $\varphi$ of second-order arithmetic to a sentence $\varphi'$ of [asynchronous HyperLTL](asynchronous-hyperltl.md) that uses only the propositions $\{\#, \$, \dagger\}$ and whose trajectory quantifier is universal, such that $(\mathbb N, +, \cdot, <, \in) \models \varphi$ if and only if $\mathcal T_0 \models \varphi'$.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on

- [An alternating clock detects lockstep advancement](alternating-clock-detects-advancement.md)

## Expansion

- Define truth in second-order arithmetic: whether a sentence with first-order quantifiers over natural numbers and second-order quantifiers over sets of natural numbers holds in $(\mathbb N, +, \cdot, <, \in)$ (Regaud and Zimmermann, Section 2.2).
- Prove that some finite transition system has exactly the traces over $\{\#, \dagger\}$ and the traces over $\{\$, \dagger\}$ along each of which $\dagger$ alternates (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that every sentence of second-order arithmetic can be brought, in polynomial time, to an equivalent sentence in prenex normal form (used without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that if the truth value of a proposition $\dagger$ alternates along the trace assigned to $x$, then for every trajectory, every step $i$ and every pointer assignment that is defined on all bound trace variables, $x$ among them, the formula $\dagger_x \leftrightarrow \neg \mathbf X \dagger_x$ holds at step $i$ exactly when the trajectory moves $x$ at step $i$. Conclude that $\mathbf G(\dagger_x \leftrightarrow \neg \mathbf X \dagger_x)$, evaluated at step $0$ with all pointers at $0$, holds exactly when the trajectory moves $x$ at every step, as in [the test for lockstep advancement](alternating-clock-detects-advancement.md). Evaluated at a later step it says nothing about pauses before that step (used without proof in Regaud and Zimmermann, Remark 2, citing Bozzelli, Peron and Sánchez).

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 183–199, doi:10.4204/EPTCS.454.13; read as arXiv:2606.06091v2, <https://arxiv.org/abs/2606.06091v2>: Section 2.2, Remark 2 and the lower-bound part of the proof of Theorem 4.
