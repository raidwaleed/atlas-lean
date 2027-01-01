# Upper barrier for the prey under a generalized Holling response

In the [predator–prey model with generalized Holling response, mutual interference and a refuge](predator-prey-model-with-generalized-holling-response-and-refuge.md), let $r = 1$ and $m_1 < 1$, and let $x_{10} > 0$ satisfy

$$x_{10}^{1-m_1}\,(x_{10} + d)^{m_1} \le \frac{w_0}{a_1}.$$

Then there are a time $T^{**} > 0$, a number $X_2$ and a function $\ell : \mathbb{R} \to \mathbb{R}$ with $\ell(t) \to 0$ as $t$ tends to $T^{**}$ from below such that every positive solution $(x_1, x_2)$ on $[0, T)$ with $x_1(0) = x_{10}$ and $x_2(0) \ge X_2$ satisfies $T \le T^{**}$ and $x_1(t) \le \ell(t)$ for every $t \in [0, T)$.

See also [Extinction time of the prey under a generalized Holling response](extinction-time-of-the-prey-under-a-generalized-holling-response.md) and [Prey refuge and finite-time extinction under a generalized Holling response](prey-refuge-and-finite-time-extinction.md).

## Proof sketch

With $u = 1/x_1$ the prey equation becomes

$$\dot u = -a_1 u + b_1 + w_0 \frac{u^2}{(1 + d u)^{m_1}} x_2^{m_2},$$

so $x_1$ tends to $0$ when $u$ tends to infinity. Since $\dot x_2 \ge -a_2 x_2$, the predator stays above $x_2(0) e^{-a_2 t}$, so for a given time a large enough $x_2(0)$ gives $x_2^{m_2} \ge 1$ up to that time. Then $\dot u \ge F(u)$ with $F(u) = -a_1 u + b_1 + w_0 u^2 (1 + d u)^{-m_1}$. The function $u (1 + d u)^{-m_1}$ increases with $u > 0$, so the condition on $x_{10}$ gives $F(u) \ge b_1$ for all $u \ge 1/x_{10}$. For large $u$ the last term of $F$ grows like $u^{2 - m_1}$ with $2 - m_1 > 1$, so the solution of $\dot{\tilde u} = F(\tilde u)$ that starts at $1/x_{10}$ blows up in finite time. Since $u \ge \tilde u$, the prey density is at most $1/\tilde u$, which tends to $0$ at the blow-up time.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 4 (Theorem 4.1 and the final display of its proof, for the condition on $x_{10}$) (not read; unverified), <https://doi.org/10.48550/arXiv.2003.02712>.
