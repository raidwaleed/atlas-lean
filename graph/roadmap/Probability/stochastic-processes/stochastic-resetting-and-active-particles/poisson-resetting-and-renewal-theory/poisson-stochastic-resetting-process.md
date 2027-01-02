# Stochastic process under Poisson resetting

Let $X^{(0)}, X^{(1)}, X^{(2)}, \dots$ be functions of a time $s \ge 0$ and of a sample point, with values in a set $E$, and let $\Delta_1, \Delta_2, \dots$ be real functions of the sample point. Put $\tau_0 = 0$ and $\tau_k = \Delta_1 + \dots + \Delta_k$ for $k \ge 1$, and let $N_t$ be the [number of $k \ge 1$ with $\tau_k \le t$](../../../point-processes/poisson-processes/count.md), read as $0$ when there are infinitely many. For runs $X^{(k)}$ and durations $\Delta_k$ put

$$
X_t^{(r)} = X_{t - \tau_{N_t}}^{(N_t)} \qquad (t \ge 0),
$$

where a negative time $t - \tau_{N_t}$ is read as $0$.

This is the **process with Poisson resetting to $x_r$ at rate $r$** in the following setting. Let $E$ be a Polish state space, let $x_0, x_r \in E$, let $r > 0$, and fix a time-homogeneous family of laws $(\mathbb{P}_x)_{x \in E}$ of a càdlàg stochastic process on $E$. The runs are mutually independent copies of this process, $X^{(0)}$ started at $x_0$ and $X^{(k)}$, for $k \ge 1$, started at $x_r$. The durations $\Delta_k$ are independent, exponentially distributed with rate $r$, and independent of the runs, so that $\tau_1, \tau_2, \dots$ are almost surely the arrival times of a Poisson process of rate $r$. The formula itself does not depend on $r$, on $x_0$ and $x_r$, or on these assumptions on the laws.

## Remarks

In this setting almost surely $0 < \tau_1 < \tau_2 < \cdots$ and $\tau_k \to \infty$. Then $X^{(r)}$ follows the run $X^{(k)}$ on $[\tau_k, \tau_{k+1})$ and restarts from $x_r$ at each $\tau_k$ with $k \ge 1$, so its paths are càdlàg. This is not part of the formal statement.

In this setting, for a target set $A \subset E$ with $x_0, x_r \notin A$, the **first-passage time under resetting** is $T_r = \inf\{t \ge 0 : X_t^{(r)} \in A\}$, with $T_r = \infty$ when there is no such $t$. This is not part of the formal statement.

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 2, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
