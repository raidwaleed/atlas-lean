# Stability of the positive steady state of the Michaelis–Menten Selkov system

Let $\gamma > 1$, $\alpha, \beta > 0$ and $0 < \nu < 1$. The *Michaelis–Menten Selkov system* is

$$\frac{dx}{d\tau} = 1 - \frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)}, \qquad \frac{dy}{d\tau} = \alpha\left[\frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)} - y\right].$$

Here $y^{\gamma}$ is the real power for $y > 0$ and $|y|^{\gamma}\cos(\pi\gamma)$ for $y \le 0$, and a quotient with denominator $0$ is $0$. These two conventions do not matter near the steady state.

Let $x^* = \frac{1 + \beta\nu}{1 - \nu}$, so that $(x^*, 1)$ is the [positive steady state](positive-steady-state-of-the-michaelis-menten-selkov-system.md), and let $J$ be the Jacobian matrix of the right-hand side at $(x^*, 1)$. A *solution* on $[0,\infty)$ is a function $z : \mathbb{R} \to \mathbb{R}^2$ that has the derivative given by the system at every $\tau \ge 0$ (a two-sided derivative, also at $\tau = 0$), and $\lVert\cdot\rVert$ is the maximum norm on $\mathbb{R}^2$. For $\gamma > x^*$ put

$$\alpha_0 = \frac{(1 - \nu)^2}{\gamma(1 - \nu) - (1 + \beta\nu)} > 0.$$

1. If $\gamma \le x^*$, or if $\gamma > x^*$ and $\alpha < \alpha_0$, then both eigenvalues of $J$ have negative real part, and the steady state attracts nearby solutions exponentially: there are $\delta, C, a > 0$ such that every solution $z$ on $[0,\infty)$ with $\lVert z(0) - (x^*, 1)\rVert < \delta$ satisfies

    $$\lVert z(\tau) - (x^*, 1)\rVert \le C e^{-a\tau} \lVert z(0) - (x^*, 1)\rVert \qquad\text{for all }\tau \ge 0.$$

2. If $\gamma > x^*$ and $\alpha > \alpha_0$, then $J$ has an eigenvalue with positive real part.

See [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md) for this notion of solution, [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md) for the instability of a steady state of a field that is continuously differentiable on all of $\mathbb{R}^n$ and whose Jacobian matrix there has an eigenvalue with positive real part, and [Late-time asymptotics of the Michaelis–Menten Selkov system](late-time-asymptotics-of-the-michaelis-menten-selkov-system.md) for solutions that leave every bounded set.

## Remarks

The source's claims beyond the statement above. In item 2 the steady state is unstable. For $\gamma > x^*$ a Hopf bifurcation occurs at $\alpha = \alpha_0$.

## Proof sketch

The Jacobian matrix is

$$J = \begin{pmatrix} -\dfrac{1 - \nu}{x^*} & -\dfrac{\gamma}{x^*} \\[1ex] \alpha\,\dfrac{1 - \nu}{x^*} & \alpha\left(\dfrac{\gamma}{x^*} - 1\right) \end{pmatrix}, \qquad \operatorname{tr} J = \frac{\alpha(\gamma - x^*) - (1 - \nu)}{x^*}, \qquad \det J = \frac{\alpha(1 - \nu)}{x^*} > 0.$$

Since $\det J > 0$, both eigenvalues of $J$ have negative real part if and only if $\operatorname{tr} J < 0$, by [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md), and $J$ has an eigenvalue with positive real part if and only if $\operatorname{tr} J > 0$, by [Real 2 × 2 matrices: an eigenvalue with Re > 0 iff tr > 0 or det < 0](../../../pattern-formation/turing-patterns-and-diffusion-driven-instability/exists-eigenvalue-re-pos-iff.md). If $\gamma \le x^*$, the trace is negative. If $\gamma > x^*$, then $\alpha_0 = (1 - \nu)/(\gamma - x^*)$, and the trace has the sign of $\alpha - \alpha_0$. The estimate in item 1 follows by [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md). The two items leave out the case $\gamma > x^*$, $\alpha = \alpha_0$: there $\operatorname{tr} J = 0$ and $\det J > 0$, so the two eigenvalues are purely imaginary and not $0$.

## Sources

- P. Brechmann, A. D. Rendall, "Unbounded solutions of models for glycolysis", Journal of Mathematical Biology (2021), Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4, <https://doi.org/10.1007/s00285-021-01560-y>, PMCID PMC7819955.
