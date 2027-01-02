# Stabilization by large dispersal constants in the two-patch predation-driven dispersal model

Consider the [two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md) with dispersal constants $\rho_1, \rho_2 \ge 0$ and equal death rates $d_1 = d_2 = d$. Write $r_1 = 1$, $r_2 = r$, and for $i = 1, 2$

$$\mu_i = \frac{d}{a_i - d}, \qquad \nu_i = \frac{r_i(K_i - \mu_i)(1 + \mu_i)}{a_iK_i}, \qquad q_i = \mu_i(1 + \mu_i), \qquad A_i = \frac{r_i\mu_i(K_ia_i - a_i - K_id - d)}{a_iK_i} .$$

Suppose that $a_i > d$ and $\mu_i < K_i$ for $i = 1, 2$, and let $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ be the [interior equilibrium](interior-equilibrium-of-the-two-patch-predation-driven-dispersal-model.md). Suppose also that $A_1 > 0 > A_2$ and $A_1 + A_2 < 0$; the case $A_2 > 0 > A_1$ is the same with the indices $1$ and $2$ exchanged in all formulas, $r_1$ and $r_2$ included. For $\rho_1 > 0$ put

$$s = \frac{\rho_2\, q_1}{\rho_1\, q_2} .$$

**Theorem.** Local exponential stability is meant as in [Local exponential stability of a point](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable.md).

1. Let $\frac{A_1}{|A_2|} < s_0 \le s_1 < \frac{|A_2|}{A_1}$. Then there is $R_0$ such that $E^i$ is locally exponentially stable for all dispersal constants with $\rho_1 \ge R_0$ and $s_0 \le s \le s_1$.
2. Let $0 \le s < \frac{A_1}{|A_2|}$ or $s > \frac{|A_2|}{A_1}$. Then there is $R_0$ such that for every $\rho_1 \ge R_0$, with $\rho_2 = s\rho_1 q_2/q_1$, the Jacobian matrix of the model at $E^i$ has an eigenvalue with positive real part, and $E^i$ is unstable in the sense of the [instability criterion](instability-of-the-interior-equilibrium-in-the-two-patch-predation-driven-dispersal-model.md).
3. Let $\frac{A_1}{|A_2|} < s < \frac{|A_2|}{A_1}$, and let $\rho_1 = R$ and $\rho_2 = sRq_2/q_1$ with $R \ge 0$. Put $C_1 = \frac{d\nu_1}{q_1}(1 + \rho_1\nu_2)$, $C_2 = \frac{d\nu_2}{q_2}(1 + \rho_2\nu_1)$ and

    $$T = -(A_1 + A_2), \qquad b = A_1A_2 + d(C_1 + C_2), \qquad c = -d(A_1C_2 + A_2C_1),$$

    $$e = \frac{d^4\nu_1\nu_2}{q_1q_2}(1 + \rho_1\nu_2 + \rho_2\nu_1), \qquad H = Tbc - c^2 - T^2e .$$

    As functions of $R$, $c$ is a polynomial of degree $1$ and $H$ one of degree $2$. At least one of them has a root $R \ge 0$, and $E^i$ is locally exponentially stable for every $R$ greater than the largest such root of $c$ and $H$.
4. For the constants $\rho_i = Rq_i$ of [balanced dispersal](balanced-dispersal-in-the-two-patch-predation-driven-dispersal-model.md) with $R \ge 0$ put $m_i = \frac{d\nu_i}{q_i}$ and $X = Rd\nu_1\nu_2$. Then $C_i = m_i + X$ and, with $T$ as in item 3,

    $$c = -d(A_1m_2 + A_2m_1) + dTX, \qquad Tb - c = TA_1A_2 - d(A_1m_1 + A_2m_2) + dTX,$$

    $$e = d^2\bigl(m_1m_2 + (m_1 + m_2)X\bigr), \qquad H = c\,(Tb - c) - T^2e .$$

    $H$ is a quadratic polynomial in $X$ with the leading coefficient $d^2T^2$, and $E^i$ is locally exponentially stable whenever $X$ is larger than every real root of $c$ and of $H$. This item needs only $A_1 + A_2 < 0$, and no condition on the signs of $A_1$ and $A_2$.

The interval for $s$ contains $1$, which is the value of $s$ for the constants of item 4 with $R > 0$. Nothing is stated here for $s$ equal to an end of the interval.

## Proof sketch

The characteristic polynomial of the Jacobian matrix at $E^i$ is $\lambda^4 + T\lambda^3 + b\lambda^2 + c\lambda + e$ with $T, e > 0$. For $\rho_1, \rho_2 > 0$ dispersal changes the Jacobian matrix at $E^i$: it couples the predator equations through terms proportional to $\rho_i$, namely the entry $\partial y_i'/\partial x_j = -\rho_i\nu_i\nu_j d/q_j$ for $j \ne i$ and the summand $\rho_i\nu_1\nu_2 d/q_i$ of $\partial y_i'/\partial x_i$. For $s$ different from $\frac{A_1}{|A_2|}$ and $\frac{|A_2|}{A_1}$ and large $\rho_1$, the sign of $c$ is that of $|A_2| - A_1s$, the sign of $Tb - c$ is that of $|A_2|s - A_1$, and $e$ grows linearly. So the Routh–Hurwitz conditions $c > 0$ and $H = c(Tb - c) - T^2e > 0$ hold in items 1 and 3 and fail in item 2. In item 4, $c$ and $H$ have the positive leading coefficients $dT$ and $d^2T^2$ in $X$.

## Depends on

- [Two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md)
- [Interior equilibrium of the two-patch predation-driven dispersal model with equal death rates](interior-equilibrium-of-the-two-patch-predation-driven-dispersal-model.md)
- [Local exponential stability of a point](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable.md)
- [Instability criterion for the interior equilibrium of the two-patch predation-driven dispersal model](instability-of-the-interior-equilibrium-in-the-two-patch-predation-driven-dispersal-model.md): the meaning of instability.

## Proof depends on

- [Routh–Hurwitz criterion](../../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md)
- [Sufficient Routh–Hurwitz conditions for a real quartic](../../../../../mathematical-neuroscience/hodgkin-huxley-equilibria-under-an-applied-curre/re-neg-of-quartic-eq-zero.md)
- [Lyapunov's indirect method with existence of solutions](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)
- [Lyapunov's indirect method, instability](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

- The statement is derived here. A good expansion compares it with Theorem 3.6 of the source and states the result in Lean.

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — the model and its interior equilibrium for equal death rates (Theorem 3.6) (not read; unverified). Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; locators above refer to the arXiv version. The statement and its proof are derived here.
