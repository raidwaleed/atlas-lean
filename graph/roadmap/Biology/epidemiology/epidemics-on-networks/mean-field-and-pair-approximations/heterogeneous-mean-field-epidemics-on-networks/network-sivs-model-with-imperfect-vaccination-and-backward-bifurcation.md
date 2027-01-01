# Network SIVS model with imperfect vaccination

**Model.** On an uncorrelated network with node degrees $k = 1, \dots, n$, degree distribution $P(k)$ ($P(k) \ge 0$, $\sum_k P(k) = 1$) and mean degree $\langle k\rangle = \sum_k k P(k)$, let $S_k, I_k, V_k$ with $S_k + I_k + V_k = 1$ be the susceptible, infected and vaccinated fractions of degree-$k$ nodes, and $\Theta = \langle k\rangle^{-1}\sum_k k P(k) I_k$. With degree-dependent transmission rates $0 < \beta_V(k) < \beta_S(k)$ for vaccinated and unvaccinated nodes, vaccination rates $\varphi_k \ge 0$, waning rate $\phi > 0$ and recovery rate $\gamma > 0$:

$$
\begin{aligned}
S_k' &= \gamma I_k - \beta_S(k) S_k\Theta + \phi V_k - \varphi_k S_k, \\
I_k' &= \big[\beta_S(k) S_k + \beta_V(k) V_k\big]\Theta - \gamma I_k, \\
V_k' &= \varphi_k S_k - \beta_V(k) V_k\Theta - \phi V_k .
\end{aligned}
$$

The disease-free equilibrium is $S_k^0 = \phi/(\varphi_k + \phi)$, $I_k^0 = 0$, $V_k^0 = \varphi_k/(\varphi_k + \phi)$. An *endemic equilibrium* is an equilibrium with $S_k, I_k, V_k \ge 0$ for every $k$ and $I_k > 0$ for some $k$.

**Theorem.** Define

$$
R_0 = \frac{1}{\gamma\langle k\rangle}\sum_{k=1}^{n} \frac{k P(k)\big[\phi\beta_S(k) + \varphi_k \beta_V(k)\big]}{\varphi_k + \phi}, \qquad R_1(k) = \frac{\gamma\varphi_k\beta_V(k)\big[\beta_S(k) - \beta_V(k)\big]}{\big[\phi\beta_S(k) + \varphi_k\beta_V(k)\big]^2}
$$

and, for $\Theta \ge 0$,

$$
f(\Theta) = \frac{1}{\langle k\rangle}\sum_{k=1}^{n} \frac{k P(k)\big\{\beta_S(k)[\beta_V(k)\Theta + \phi] + \varphi_k\beta_V(k)\big\}}{[\beta_S(k)\Theta + \gamma][\beta_V(k)\Theta + \phi] + \varphi_k[\beta_V(k)\Theta + \gamma]} - 1 .
$$

1. $R_0$ is the [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) of the next-generation matrix $\gamma^{-1} F$, that is, its spectral radius, where $F$ is the $n \times n$ matrix with the entries $F_{kj} = \big[\beta_S(k) S_k^0 + \beta_V(k) V_k^0\big]\, j P(j)/\langle k\rangle$.
2. If $R_0 < 1$, then the disease-free equilibrium is locally exponentially stable: writing $x = (I_k, V_k)_{k}$ for the state and $x^0$ for the disease-free equilibrium, there are $r, C, \alpha > 0$ such that every solution on $[0, \infty)$ with $\lVert x(0) - x^0 \rVert < r$ satisfies $\lVert x(t) - x^0 \rVert \le C e^{-\alpha t} \lVert x(0) - x^0 \rVert$ for all $t \ge 0$, in the maximum norm.
3. The map that sends an endemic equilibrium to its value of $\Theta$ is a bijection from the set of endemic equilibria onto the set of roots of $f$ in $(0, 1)$. Moreover $f(0) = R_0 - 1$ and $f(1) < 0$.
4. If $R_1(k) \le 1$ for every $k$ and $R_0 > 1$, there is exactly one endemic equilibrium.
5. If $R_1(k) \le 1$ for every $k$ and $R_0 \le 1$, there is no endemic equilibrium.

## Remarks

The source's claims beyond the statement above. If $R_1(k) \le 1$ for every $k$, the bifurcation at $R_0 = 1$ is forward. Setting $\beta_S(k) = \beta k$, $\beta_V(k) = \sigma\beta k$ and $\varphi_k = \varphi$ recovers the constant-rate network vaccination model that the source generalizes.

The mechanism is that vaccinated nodes become infectable at the reduced rate $\beta_V$ and, once infected, return to the fully susceptible class, which feeds the infection when prevalence is high. This is the mechanism of a backward bifurcation: in the model infected nodes return to $S_k$ and not to $V_k$, and $\beta_V(k) < \beta_S(k)$.

See [Backward bifurcation in the network SIVS model with imperfect vaccination](backward-bifurcation-in-the-network-sivs-model.md).

See [Threshold dynamics of the network SIVS model with imperfect vaccination](threshold-dynamics-of-the-network-sivs-model-with-imperfect-vaccination.md).

## Proof sketch

New infections at the disease-free state enter class $k$ at rate $[\beta_S(k) S_k^0 + \beta_V(k) V_k^0]\Theta$. The matrix $\gamma^{-1} F$ has rank one, so $R_0$ is its trace.

In the variables $(I_k, V_k)$ the Jacobian matrix at the disease-free equilibrium is block triangular. Its diagonal blocks are $F - \gamma E$, with $E$ the identity matrix, and the diagonal matrix with the entries $-(\varphi_k + \phi)$. If $R_0 < 1$, all eigenvalues of the first block have negative real part, by [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md).

Solving the stationary equations for fixed $\Theta \ge 0$ gives $S_k, I_k, V_k$ as rational functions of $\Theta$, and $\Theta = \langle k\rangle^{-1}\sum_k k P(k) I_k$ reduces to $\Theta f(\Theta) = 0$.

The derivative $f'(\Theta)$ is the sum over $k$ of

$$
h_k(\Theta) = -[\beta_S\beta_V]^2\Theta^2 - 2\beta_S\beta_V[\phi\beta_S + \varphi_k\beta_V]\Theta + g_k, \qquad g_k = \gamma\varphi_k\beta_V(\beta_S - \beta_V) - [\phi\beta_S + \varphi_k\beta_V]^2,
$$

with nonnegative weights that are not all zero, where $\beta_S = \beta_S(k)$ and $\beta_V = \beta_V(k)$. Here $g_k \le 0$ if and only if $R_1(k) \le 1$. When every $g_k \le 0$, $f$ is strictly decreasing on $[0, 1]$. Items 4 and 5 follow from the values of $f(0)$ and $f(1)$, the continuity of $f$ and item 3.

## Sources

- W. Lv, Q. Ke, K. Li, "Dynamical analysis and control strategies of an SIVS epidemic model with imperfect vaccination on scale-free networks", *Nonlinear Dynamics* 99 (2020) 1507–1523, model (1), Section 3.1 (Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A; the simplified form of $g_k$ is derived here. <https://doi.org/10.1007/s11071-019-05371-1> (PMC7089206).
