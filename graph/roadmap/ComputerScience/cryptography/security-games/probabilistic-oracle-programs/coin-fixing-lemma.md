# Coin fixing: some fixed coins achieve at least the average success

Let $A$ be a randomized [oracle program](probabilistic-oracle-program.md) whose private coins are drawn once, at the start, uniformly from a nonempty finite set $\Omega$ (in addition to any oracle randomness). Run $A$ once against a stateful probabilistic handler, from an initial state drawn from a given distribution, and let $E$ be an event on the outcome of this run, the pair of the output and the final state. Then there exists $\omega \in \Omega$ such that the deterministic program $A_\omega$ obtained by fixing the coins to $\omega$ satisfies

$$\Pr[E \text{ with } A_\omega] \ge \Pr[E \text{ with } A].$$

Moreover, the success probability of a randomized program is the average over coins of the success probabilities of its deterministic restrictions.

## Proof sketch

The success probability is the uniform average over $\omega$ of the conditional success probabilities, and an average is at most the maximum term.

## Remarks

The source's claims beyond the statement above. For any probability space $(X, P)$ and any integrable function $f : X \to \mathbb{R}$ there is some $x \in X$ with $f(x) \ge \int_X f\,dP$: some outcome is at least the mean (Mathlib, `MeasureTheory.exists_integral_le`).

## Sources

- O. Goldreich, "Foundations of Cryptography, Volume 1: Basic Tools", Cambridge University Press, 2001.
- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- Mathlib, [`MeasureTheory.exists_integral_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Average.lean#L666), for the general statement under Remarks.
