# Survival probability and Laplace transform of one-dimensional Brownian motion

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion. It starts at $B_0 = 0$, and its paths are continuous almost surely. Fix diffusivity $D > 0$ and starting position $x_0 > 0$, and set $X_t = x_0 + \sqrt{2D}\,B_t$; then $\operatorname{Var}(X_t) = 2Dt$, since $\operatorname{Var}(B_t) = t$. Define the first-passage time to the origin $T_0 = \inf\{t \ge 0 : X_t = 0\}$, with $T_0 = \infty$ if the origin is not reached, and survival probability $Q_0(x_0, t) = \mathbb{P}_{x_0}(T_0 > t)$ for $t \ge 0$.

**Exact survival probability and Lévy–Smirnov density.** For every $t > 0$,

$$
Q_0(x_0, t) = \operatorname{erf}\!\left(\frac{x_0}{\sqrt{4 D t}}\right) = \frac{2}{\sqrt{\pi}} \int_0^{x_0 / \sqrt{4 D t}} e^{-u^2}\,du,
$$

and $T_0$ has probability density $f_0(x_0, t) = \frac{x_0}{\sqrt{4\pi D t^3}} e^{-x_0^2 / (4 D t)}$ on $(0, \infty)$: $\mathbb{P}_{x_0}(T_0 \le t) = \int_0^t f_0(x_0, u)\,du$ for every $t \ge 0$.

**Exact Laplace transforms.** For every $s > 0$, with $e^{-s T_0} = 0$ where $T_0 = \infty$,

$$
\tilde{f}_0(x_0, s) = \mathbb{E}_{x_0}\bigl[e^{-s T_0}\bigr] = \exp\!\left(-\sqrt{\frac{s}{D}}\,x_0\right), \qquad \tilde{q}_0(x_0, s) = \int_0^{\infty} e^{-s t}\,Q_0(x_0, t)\,dt = \frac{1 - e^{-\sqrt{s / D}\,x_0}}{s}.
$$

**Infinite mean hitting time.** As $t \to \infty$, $Q_0(x_0, t) \sim \frac{x_0}{\sqrt{\pi D t}}$. The mean hitting time is infinite: $\mathbb{E}_{x_0}[T_0] = \int_0^{\infty} Q_0(x_0, t)\,dt = +\infty$.

## Remarks

The process $X$ is one-dimensional diffusion started at $x_0>0$, and it is not stopped at $0$. The origin is the absorbing target of the first-passage problem: almost surely $T_0<\infty$ and $X_{T_0}=0$. The mean hitting time diverges since $Q_0(x_0, t) \sim \frac{x_0}{\sqrt{\pi D t}}$ as $t \to \infty$. This is not part of the formal statement.

## Proof sketch

The proof uses [Law of the hitting time of a level](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/measure-hitting-le.md) and [Reflection principle](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md).

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), Chapter 2, Sections 2.6 and 2.8, [Springer](https://doi.org/10.1007/978-1-4612-0949-2).
- S. Redner, *A Guide to First-Passage Processes*, Cambridge University Press (2001), Chapter 3, Section 3.2, [Cambridge University Press](https://doi.org/10.1017/CBO9780511606014).
- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
