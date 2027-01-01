# Reachability of the last state of a two-counter machine

Let $M = (Q, \delta)$ be a [two-counter machine with a total transition function](two-counter-machine-with-a-total-transition-function.md), with states $Q = \{1, \dots, n\}$, $n \ge 1$.

A *configuration* is a triple $(q, c_1, c_2) \in Q \times \mathbb N \times \mathbb N$, and the transition $\tau = ((i, b_1, b_2), (j, d_1, d_2))$ of $M$ leads from $(q, c_1, c_2)$ to $(j, c_1 + d_1, c_2 + d_2)$ when $q = i$ and, for $k = 1, 2$, $c_k = 0$ exactly when $b_k = 0$.

A sequence $\tau_1, \dots, \tau_m$ of transitions, $m \ge 0$, is a *computation from $(1, 0, 0)$* if there are configurations $\gamma_0 = (1, 0, 0), \gamma_1, \dots, \gamma_m$ such that $\tau_l$ leads from $\gamma_{l-1}$ to $\gamma_l$ for $1 \le l \le m$; it *ends in* the state of $\gamma_m$.

State $n$ is *reachable from state $1$* if some computation from $(1, 0, 0)$ ends in $n$.

## Remarks

Derived here: the empty computation ends in state $1$, so state $n$ is reachable when $n = 1$.

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 4, Definition 18 and the definition of computations and of the reachability problem, pp. 14–15.
