# With drift, both predator populations of the two-patch additional-food model stay positive and bounded

Take the two-patch additional-food model of the page on [predator blow-up and drift](drift-prevents-predator-blow-up-in-the-two-patch-additional-food-model.md), with pest densities $x_1, x_2$ and predator densities $y_1, y_2$ in the patches $\Omega_1$ and $\Omega_2$, positive carrying capacities $k_p, k_c$, conversion efficiencies $\epsilon_1, \epsilon_2$ and death rates $\delta_1, \delta_2$, and $\alpha, \xi, q_1, q_2 \ge 0$. Suppose that

$$
\frac{\epsilon_1\xi}{1 + \alpha\xi} < \delta_1 + q_1 .
$$

Then for every solution on $[0, \infty)$ with $x_1(0), y_1(0), x_2(0), y_2(0) > 0$ there is a number $M$ with $0 < y_1(t) \le M$ and $0 < y_2(t) \le M$ for all $t \ge 0$.

## Remarks

The source states only that the predator population stays bounded, for $q_1, q_2 > 0$ and $\max\bigl(1, \epsilon_1\xi/(1 + \alpha\xi)\bigr) < \delta_1 + q_1$. The form here, with both populations and their positivity, is derived here. For each fixed positive arrival rate both predator densities remain bounded under the drift inequality for all nonnegative initial densities, even when some are zero.

## Proof sketch

The total $W_1 = \epsilon_1 x_1 + y_1$ is bounded by the page on predator blow-up and drift. Then $W_2 = \epsilon_2 x_2 + y_2$ satisfies $\dot W_2 \le \epsilon_2 x_2(1 - x_2/k_c) - \delta_2 y_2 + q_2 y_1$, hence is bounded.

## Sources

- Urvashi Verma, Aniket Banerjee and Rana D. Parshad, "T(w)o Patch or Not T(w)o Patch: A Novel Biocontrol Model", Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743, <https://doi.org/10.1002/mma.70800>; numbering as in arXiv:2310.17003: Theorem 1 (Section 2.1) and Theorems 4–5 (Section 3.1).
