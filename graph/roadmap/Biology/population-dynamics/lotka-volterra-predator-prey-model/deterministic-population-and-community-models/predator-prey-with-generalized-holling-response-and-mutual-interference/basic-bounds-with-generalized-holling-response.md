# Basic bounds for the predator–prey model with generalized Holling response

In the [predator–prey model with generalized Holling response, mutual interference and a refuge](predator-prey-model-with-generalized-holling-response-and-refuge.md), let $r = 1$ and take the system on $x_1, x_2 \ge 0$. Put

$$M = \frac{w_1 (a_1 + a_2)^2}{4 a_2 b_1}.$$

Let $x_{10}, x_{20} > 0$.

1. There is a solution on $[0, \infty)$ with $x_1(0) = x_{10}$, $x_2(0) = x_{20}$ and $x_1(t), x_2(t) \ge 0$ for every $t \ge 0$. It extends every positive solution with these initial values.
2. Every solution on $[0, \infty)$ with these initial values and $x_1, x_2 \ge 0$ satisfies $w_1 x_1(t) + w_0 x_2(t) \le \max(w_1 x_{10} + w_0 x_{20}, M)$ for every $t \ge 0$.
3. The system is *dissipative*: there is a bounded set $B \subset [0, \infty)^2$, the same for all $x_{10}, x_{20} > 0$, such that every solution as in item 2 is in $B$ for all sufficiently large $t$. The set of all $(x_1, x_2)$ with $x_1, x_2 \ge 0$ and $w_1 x_1 + w_0 x_2 \le M + 1$ is such a set.
4. Every solution as in item 2 satisfies $\limsup_{t \to \infty} x_1(t) \le a_1/b_1$, also if $x_1$ becomes $0$ at a finite time.

See also [Bounds for positive solutions with generalized Holling response](bounds-for-solutions-with-generalized-holling-response.md) and [Eventual bound for the prey under a generalized Holling response](eventual-bound-for-the-prey-under-a-generalized-holling-response.md).

## Depends on

- [Predator–prey model with generalized Holling response, mutual interference and a refuge](predator-prey-model-with-generalized-holling-response-and-refuge.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Bounds for positive solutions with generalized Holling response](bounds-for-solutions-with-generalized-holling-response.md)

## Expansion

- The statement is derived here from the pages under its proof prerequisites. A good expansion compares it with Lemmas 2.1–2.3 of the source, and with what the source calls dissipative, and cites a published source that proves it or states it in Lean.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 2 (Lemmas 2.1–2.3) (not read; unverified), <https://doi.org/10.48550/arXiv.2003.02712>. The statement and its proof are derived here.
