# McDonald–Siegel option to invest: the optimal ratio of project value to cost

A firm can invest once, at a time of its choice. If it invests at time $t$, it pays the cost $I_t$ and receives a project of value $V_t$, where

$$dV_t = a_V V_t \, dt + s_V V_t \, dW_t, \qquad dI_t = a_I I_t \, dt + s_I I_t \, dZ_t,$$

with constants $V_0, I_0 > 0$, $a_V, a_I \in \mathbb{R}$ and $s_V, s_I \ge 0$. Here $W$ and $Z$ are standard Brownian motions for one filtration, which is right-continuous and contains the null sets, with constant correlation $\rho \in [-1, 1]$, that is, $d\langle W, Z \rangle_t = \rho \, dt$. Suppose that $\sigma^2 = s_V^2 + s_I^2 - 2 \rho s_V s_I$ is positive and that the discount rate $r$ satisfies $r > a_V$. Then the quadratic equation

$$\tfrac12 \sigma^2 \beta (\beta - 1) + (a_V - a_I) \beta + a_I - r = 0$$

has exactly one root $\beta > 1$. Put $C^* = \beta / (\beta - 1)$.

Among all stopping times $T$ of the filtration with values in $[0, \infty]$, the expected discounted gain

$$E\bigl[ e^{-rT} (V_T - I_T)^+ \bigr],$$

in which the gain is read as $0$ on $\{T = \infty\}$, is largest for $T^* = \inf \{ t \ge 0 : V_t \ge C^* I_t \}$, with $\inf \emptyset = \infty$, the first time at which the ratio of value to cost is at least $C^*$; this is $0$ if $V_0 \ge C^* I_0$. The largest value is

$$(C^* - 1)\, I_0 \Bigl( \frac{V_0}{C^* I_0} \Bigr)^{\beta} \quad \text{if } V_0 \le C^* I_0, \qquad V_0 - I_0 \quad \text{if } V_0 > C^* I_0.$$

Since $C^* > 1$, for $I_0 < V_0 < C^* I_0$ it is better to wait than to invest at once, although the project is worth more than its cost.

## Expansion

By the choice of $\beta$ the process $e^{-rt} V_t^\beta I_t^{1 - \beta}$ is a positive martingale. The convex function $x \mapsto (C^* - 1)(x / C^*)^\beta$ is tangent to $x \mapsto x - 1$ at $C^*$, so it lies above $(x - 1)^+$ for all $x > 0$. This gives the upper bound for $V_0 \le C^* I_0$, and $T^*$ attains it, because until $T^*$ the martingale is dominated by a multiple of $\sup_t e^{-rt} V_t$, which is integrable as $r > a_V$, and the martingale stopped at $T^*$ tends to $0$ where $T^* = \infty$. If $V_0 > C^* I_0$, let $S$ be the first time at which the ratio is $C^*$. Until $S$ the process $e^{-rt}(V_t - I_t)$ is positive and has a nonpositive drift. After $S$, the first case, applied from time $S$ on, bounds the expected discounted gain by $e^{-rS}(V_S - I_S)$. So no stopping time gives more than $V_0 - I_0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of McDonald and Siegel for the optimal ratio of project value to investment cost, compare the statement and its assumptions on the parameters with it and give the place.

## Depends on

- [Filtrations and stopping times](../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Quadratic covariation of semimartingales](../../../Probability/stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)
- [An Itô representation driven by a real Brownian motion](../../../Probability/stochastic-calculus/it-s-formula/ito-representation.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Optional stopping for right-continuous martingales](../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)

## Sources

- R. McDonald and D. Siegel, "The value of waiting to invest", *The Quarterly Journal of Economics* 101 (1986), 707–727 (not read; unverified).
- A. K. Dixit and R. S. Pindyck, *Investment under Uncertainty*, Princeton University Press, 1994 (not read; unverified).
