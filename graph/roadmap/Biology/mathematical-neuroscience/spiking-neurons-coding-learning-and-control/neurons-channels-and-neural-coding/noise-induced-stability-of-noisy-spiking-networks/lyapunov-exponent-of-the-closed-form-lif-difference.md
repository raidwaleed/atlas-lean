# Lyapunov exponent of the closed-form difference of two noisy LIF trajectories

Let $a_1 \in \mathbb{R}$ and $a_2, b_2 \ge 0$ with $a_2 \le |a_1|\,b_2 \le a_2 + b_2$, and let $W^1, \ldots, W^d$ be standard real Brownian motions on a probability space $(\Omega, P)$, indexed by time $t \ge 0$; no independence between them is assumed. For $\epsilon_0 \in \mathbb{R}^d$ with the Euclidean norm, let $\epsilon_t$ be the closed-form process with coordinates

$$\epsilon^i_t = \epsilon^i_0 \exp\Bigl(\bigl(a_1 - \tfrac12 a_1^2 b_2^2\bigr) t + a_1 b_2 W^i_t\Bigr), \qquad 1 \le i \le d,$$

coordinate by coordinate a geometric Brownian motion. Then, almost surely, for every $\epsilon_0 \ne 0$,

$$\frac1t \log \lVert \epsilon_t \rVert \longrightarrow a_1 - \tfrac12 a_1^2 b_2^2 \qquad (t \to \infty),$$

so the sample Lyapunov exponent $L_E = \limsup_{t \to \infty} \frac1t \log \lVert \epsilon_t \rVert$ equals $a_1 - \frac12 a_1^2 b_2^2$, and

$$a_1 - \tfrac12 a_2^2 - b_2^2 - 2a_2 b_2 \;\le\; L_E \;\le\; a_1 - \tfrac12 a_2^2 + \tfrac12 b_2^2 + a_2 b_2 .$$

The exceptional null set does not depend on $\epsilon_0$. The case $\epsilon_0 = 0$ is excluded: then $\epsilon_t = 0$ for all $t$. The closed form is taken as given here; it is the solution of $d\epsilon^i_t = a_1 \epsilon^i_t\,dt + a_1 b_2 \epsilon^i_t\,dW^i_t$ from $\epsilon_0$.

## Sources

- G. Ma, R. Yan, H. Tang, Exploiting noise as a resource for computation and learning in spiking neural networks, Patterns 4 (2023), 100831, Theorem 1 (not read; unverified), for the two bounds. <https://doi.org/10.1016/j.patter.2023.100831>

The limit is derived here.
