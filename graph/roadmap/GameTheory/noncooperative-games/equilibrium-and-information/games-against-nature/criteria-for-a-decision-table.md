# The criteria of Wald, Savage, Hurwicz and Laplace for a decision table

A *decision table* consists of a finite nonempty set $A$ of actions, a finite nonempty set $\Omega$ of states and a function $u : A \times \Omega \to \mathbb{R}$. The number $u(a, \omega)$ is the payoff of the action $a$ in the state $\omega$, and larger payoffs are better. The *regret* of the action $a$ in the state $\omega$ is

$$
r(a, \omega) = \max_{a' \in A} u(a', \omega) - u(a, \omega).
$$

Each of the following criteria selects a set of actions.

- *Wald's criterion* (maximin payoff) selects the actions $a$ that maximize $\min_{\omega \in \Omega} u(a, \omega)$.
- *Savage's criterion* (minimax regret) selects the actions $a$ that minimize $\max_{\omega \in \Omega} r(a, \omega)$.
- *Hurwicz's criterion* with pessimism index $\alpha \in [0, 1]$ selects the actions $a$ that maximize $\alpha \min_{\omega \in \Omega} u(a, \omega) + (1 - \alpha) \max_{\omega \in \Omega} u(a, \omega)$.
- *Laplace's criterion* selects the actions $a$ that maximize the average payoff $\frac{1}{|\Omega|} \sum_{\omega \in \Omega} u(a, \omega)$.

In particular, each criterion selects at least one action, because $A$ is finite and nonempty, and Hurwicz's criterion with $\alpha = 1$ is Wald's criterion.

## Expansion

- Source-check: look in Milnor's article for the definitions of the four criteria, compare them with this page, in particular which of the two terms carries the index $\alpha$, and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Milnor, "Games against nature", in R. M. Thrall, C. H. Coombs and R. L. Davis (eds.), *Decision Processes*, Wiley, 1954 (not read; unverified).
- R. D. Luce and H. Raiffa, *Games and Decisions*, Wiley, 1957 (not read; unverified).
