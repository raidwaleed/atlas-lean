# Extinction time of the prey under a generalized Holling response

In the [predator–prey model with generalized Holling response, mutual interference and a refuge](predator-prey-model-with-generalized-holling-response-and-refuge.md), let $r = 1$ and $m_1 < 1$, and let $x_{10} > 0$ satisfy

$$x_{10}^{1-m_1}\,(x_{10} + d)^{m_1} \le \frac{w_0}{a_1}.$$

Then there is a number $X_2$ such that for every $x_{20} > 0$ with $x_{20} \ge X_2$ there are a time $T > 0$ and a positive solution $(x_1, x_2)$ on $[0, T)$ with $x_1(0) = x_{10}$, $x_2(0) = x_{20}$ and $x_1(t) \to 0$ as $t$ tends to $T$ from below.

The condition on $x_{10}$ holds for all sufficiently small $x_{10} > 0$, so there are positive initial data for which the prey density tends to $0$ at a finite time. The condition is the comparison inequality $a_1 u_0 (1 + d u_0)^{m_1} \le w_0 u_0^2$ for $u_0 = 1/x_{10}$.

At $m_1 = 1$ the conclusion of the theorem fails for all positive initial data: the prey equation reads $\dot x_1 = x_1[a_1 - b_1x_1 - w_0x_2^{m_2}/(x_1+d)]$, whose bracket is bounded below along bounded solutions, so $x_1$ stays positive and the prey does not go extinct in finite time.

See also [Upper barrier for the prey under a generalized Holling response](upper-barrier-for-the-prey-under-a-generalized-holling-response.md) and [Prey refuge and finite-time extinction under a generalized Holling response](prey-refuge-and-finite-time-extinction.md).

## Remarks

The final display of the proof in the source writes the condition on $x_{10}$ with $a_0$ for $a_1$ (not read; unverified).

For $m_1 < 1$ the response $(x_1/(x_1 + d))^{m_1}$ has infinite slope at $x_1 = 0$. So for a fixed $x_2 > 0$ the right-hand side of the prey equation is not Lipschitz in $x_1$ on any interval $[0, \varepsilon)$ with $\varepsilon > 0$. Backward in time, uniqueness fails at every point $(0, y)$ with $y > 0$: besides the solution with $x_1 = 0$, there is a solution through this point whose prey density is positive just before. Where the right-hand side is locally Lipschitz, as for $m_1 = 1$ and $x_2 > 0$, uniqueness keeps a positive solution from reaching a point with $x_1 = 0$ and $x_2 > 0$ at a finite time. This paragraph is derived here and is not part of the statement above.

## Depends on

- [Predator–prey model with generalized Holling response, mutual interference and a refuge](predator-prey-model-with-generalized-holling-response-and-refuge.md)

## Proof depends on

- [Upper barrier for the prey under a generalized Holling response](upper-barrier-for-the-prey-under-a-generalized-holling-response.md)
- [Bounds for positive solutions with generalized Holling response](bounds-for-solutions-with-generalized-holling-response.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Expansion

- The statement is derived here from the pages under its proof prerequisites. A good expansion compares it with Theorem 4.1 of the source and with the proof given there, and cites a published source that proves it or states it in Lean.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 2 (the model) and Section 4 (Theorem 4.1 and the final display of its proof, for the condition on $x_{10}$) (not read; unverified), <https://doi.org/10.48550/arXiv.2003.02712>. The statement and its proof are derived here.
