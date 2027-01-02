# Two-counter machines with a total transition function

A *two-counter machine* with a total transition function is a pair $M = (Q, \delta)$ of a finite set of states $Q = \{1, \dots, n\}$ with $n \ge 1$ and a total function $\delta \colon Q \times \{0, 1\}^2 \to Q \times \{-1, 0, 1\}^2$ such that, whenever $\delta(i, b_1, b_2) = (j, d_1, d_2)$, $d_k = -1$ implies $b_k = 1$ for $k = 1, 2$. Here $i$ is the present state, $b_k = 0$ stands for the value $0$ of counter $k$ and $b_k = 1$ for a positive value, $j$ is the next state, and $d_k$ is the change of counter $k$.

Its *transitions* are the pairs $\tau = ((i, b_1, b_2), (j, d_1, d_2))$ with $\delta(i, b_1, b_2) = (j, d_1, d_2)$.

See [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md).

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 4, Definition 18, pp. 14–15.
