# Prey refuge and finite-time extinction under a generalized Holling response

In the [predator–prey model with generalized Holling response, mutual interference and a refuge](predator-prey-model-with-generalized-holling-response-and-refuge.md), let $0 < x_{10} < a_1/b_1$ and $K_2 > 0$. Then there is $r^* > 0$, depending on $x_{10}$, $K_2$ and the constants of the model, such that for every $r$ with $0 \le r < r^*$ and every positive solution $(x_1, x_2)$ on $[0, T)$ with $x_1(0) = x_{10}$ and $x_2(t) \le K_2$ for all $t \in [0, T)$,

$$x_1(t) \ge x_{10} \quad\text{for every } t \in [0, T).$$

See also [Extinction time of the prey under a generalized Holling response](extinction-time-of-the-prey-under-a-generalized-holling-response.md) and [Bounds for positive solutions with generalized Holling response](bounds-for-solutions-with-generalized-holling-response.md).

## Proof sketch

With $u = 1/x_1$ the prey equation gives

$$\dot u \le -a_1 u + b_1 + w_0 \frac{r^{m_1}}{d^{m_1}} u^{2-m_1} K_2^{m_2}.$$

At $u = 1/x_{10}$ the first two terms add up to a negative number, since $1/x_{10} > b_1/a_1$, and the last term is small when $r$ is small. So $u$ cannot rise above $1/x_{10}$.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.2003.02712>.
