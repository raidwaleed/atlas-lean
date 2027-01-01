# Drift prevents predator blow-up in the two-patch additional-food model

**Model.** An AF patch $\Omega_1$ (pest $x_1$, predator $y_1$) and a crop field $\Omega_2$ (pest $x_2$, predator $y_2$) are coupled by one-way predator drift at rate $q_1$ out of $\Omega_1$ that arrives in $\Omega_2$ at rate $q_2$:

$$\begin{aligned}
\dot x_1 &= x_1\left(1 - \frac{x_1}{k_p}\right) - \frac{x_1 y_1}{1 + x_1 + \alpha\xi}, &\quad \dot y_1 &= \epsilon_1\,\frac{x_1 + \xi}{1 + x_1 + \alpha\xi}\, y_1 - \delta_1 y_1 - q_1 y_1,\\
\dot x_2 &= x_2\left(1 - \frac{x_2}{k_c}\right) - \frac{x_2 y_2}{1 + x_2}, &\quad \dot y_2 &= \epsilon_2\,\frac{x_2}{1 + x_2}\, y_2 - \delta_2 y_2 + q_2 y_1,
\end{aligned}$$

where AF of quantity $\xi$ and, for $\alpha > 0$, quality $1/\alpha$ is supplied only in $\Omega_1$. The carrying capacities $k_p, k_c$, the conversion efficiencies $\epsilon_1, \epsilon_2$ and the death rates $\delta_1, \delta_2$ are positive, and $\alpha, \xi, q_1, q_2 \ge 0$. Solutions are taken on $[0, \infty)$.

**Theorem.** Let $\xi_{\mathrm{critical}} = \delta_1/(\epsilon_1 - \alpha\delta_1)$.

1. Without drift out of $\Omega_1$ ($q_1 = 0$), if $\epsilon_1 > \delta_1$, $\epsilon_1 > \alpha\delta_1$ and $\xi > \xi_{\mathrm{critical}}$, then $y_1(t) \to \infty$ as $t \to \infty$ for every solution with $x_1(0), y_1(0) > 0$: the predator population $y_1$ blows up in infinite time.
2. With drift, if

    $$\frac{\epsilon_1\xi}{1 + \alpha\xi} < \delta_1 + q_1,$$

    then $y_1$ is bounded on $[0, \infty)$ for every solution with $x_1(0), y_1(0) > 0$.

Both parts hold for every arrival rate $q_2 \ge 0$, without a condition on $\epsilon_2$ and $\delta_2$ beyond their signs, and for all $x_2(0)$ and $y_2(0)$.

## Remarks

The source states part 1 for $q_1 = q_2 = 0$ and part 2 for $q_1, q_2 > 0$ under the stronger hypothesis $\max\bigl(1, \epsilon_1\xi/(1 + \alpha\xi)\bigr) < \delta_1 + q_1$, both with $\epsilon_i > \delta_i$. That both predator populations stay bounded when all four initial densities are positive has [its own page](both-predator-populations-stay-positive-and-bounded-under-drift.md). In the no-drift growth regime y₁ tends to infinity also when x₁ starts at zero and y₁ starts positive, since x₁ remains zero and y₁ grows exponentially.

The source's claims beyond the statement above. In the crop field the pest-free state can then become globally attracting, so pest extinction is achieved without predator explosion. The source also treats symmetric dispersal between the two patches (its Theorems 4–5), with a boundedness condition of the form $\delta_1 + \delta_2 > \xi/(1 + \alpha\xi) > \delta_1$; that system is not part of this statement.

## Proof sketch

In the single-patch AF model with $\xi > \xi_{\mathrm{critical}}$ the predator nullcline leaves the positive quadrant: the pest goes extinct only as $t \to \infty$, while the AF alone supplies per-capita predator growth $\epsilon_1\xi/(1 + \alpha\xi) - \delta_1 > 0$, so $y_1$ grows without bound. Drift acts as an extra death rate in $\Omega_1$; the hypothesis gives $\epsilon_1\xi/(1+\alpha\xi) < \delta_1 + q_1$, so $W_1 = \epsilon_1 x_1 + y_1$ satisfies $\dot W_1 \le \epsilon_1 x_1(1 - x_1/k_p) - \big(\delta_1 + q_1 - \epsilon_1\xi/(1+\alpha\xi)\big)y_1$ and stays bounded. ($y_1$ need not decay: the source's proof uses $(x_1+\xi)/(1+x_1+\alpha\xi) \le \xi/(1+\alpha\xi)$, which fails when $\xi < 1 + \alpha\xi$.)

## Sources

- Urvashi Verma, Aniket Banerjee and Rana D. Parshad, "T(w)o Patch or Not T(w)o Patch: A Novel Biocontrol Model", Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743, <https://doi.org/10.1002/mma.70800>; numbering as in arXiv:2310.17003: Theorem 1 (Section 2.1) and Theorems 4–5 (Section 3.1).
