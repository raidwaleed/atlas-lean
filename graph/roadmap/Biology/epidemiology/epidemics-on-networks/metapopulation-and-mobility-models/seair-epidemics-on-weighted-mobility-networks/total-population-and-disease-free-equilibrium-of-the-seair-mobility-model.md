# Total population and disease-free equilibrium of the SEAIR mobility model

Consider the [SEAIR model on a weighted mobility graph](seair-model-on-a-weighted-mobility-graph.md) with finitely many cities, real weights $\omega(x,y)$ and real parameters. The total population of a state is $\sum_x \big(S(x) + E(x) + A(x) + I(x) + R(x)\big)$. For a function $N^*$ on the cities let $(N^*, 0, 0, 0, 0)$ be the state with $S = N^*$ and $E = A = I = R = 0$. A forward solution is a solution of the system at every time $t \ge 0$, with a two-sided derivative also at $t = 0$.

1. If travel is balanced, $\omega(y,x)N^*(x) = \omega(x,y)N^*(y)$ for all $x, y$, then $(N^*, 0, 0, 0, 0)$ is an equilibrium of the system.
2. At every state, the right-hand sides of the five equations, summed over all cities, add up to $0$.
3. Along every forward solution the total population is constant for $t \ge 0$.
4. If a forward solution converges to $(N^*, 0, 0, 0, 0)$ as $t \to \infty$, then its total population at time $0$ is $\sum_x N^*(x)$.
5. If $\sum_x N^*(x) > 0$, then no forward solution with $S, E, A, I, R \ge 0$ and $S = 2N^*$ at time $0$ converges to $(N^*, 0, 0, 0, 0)$ as $t \to \infty$.

See [Infected classes of the SEAIR mobility model below the reproduction threshold](infected-classes-of-the-seair-mobility-model-below-the-reproduction-threshold.md) for the behaviour of $E$, $A$ and $I$, under the hypotheses stated there.

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 2 (weighted network model and graph operators), Section 3 (Theorem 3.1), <https://doi.org/10.48550/arXiv.2008.08152>.
