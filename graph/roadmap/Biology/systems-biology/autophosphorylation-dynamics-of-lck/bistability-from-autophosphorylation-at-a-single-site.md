# Bistability from autophosphorylation at a single site

Consider the reduced equation $y' = f(y)$ of the [mass-action model of autophosphorylation at a single site](autophosphorylation-at-a-single-site/mass-action-model.md), obtained with no external kinase ($C = 0$) and the Michaelis–Menten reduction for the phosphatase, where $y$ is the concentration of the phosphorylated form and

$$
f(y) = k_1(A-y)^2 + k_8(A-y)\,y - \frac{B k_4\, y}{K_{M1} + y}.
$$

Let $A = k_1 = k_4 = 1$, $k_8 = 13$, $B = 5$ and $K_{M1} = 1/6$. Then $\alpha = k_8/k_1 > 2$ and $A^2 k_1 < B k_4$, and the following holds.

1. The steady states $y \ge 0$ are exactly $1/6$, $1/4$ and $1/3$.
2. The derivative of $f$ is $-1/2$ at $1/6$, $1/5$ at $1/4$ and $-1/3$ at $1/3$. So all three steady states are hyperbolic.
3. The steady states $1/6$ and $1/3$ are locally exponentially stable: for each of them, called $y^*$, there are $\rho, C, \lambda > 0$ such that every solution $y$ on $[0, \infty)$ with $|y(0) - y^*| < \rho$ satisfies $|y(t) - y^*| \le C e^{-\lambda t} |y(0) - y^*|$ for every $t \ge 0$.
4. The steady state $1/4$ is unstable: there is $\varepsilon > 0$ such that for every $\eta > 0$ there are $y_0$ with $|y_0 - 1/4| < \eta$, a time $T \ge 0$ and a solution $y$ on $[0, T]$ with $y(0) = y_0$ and $|y(T) - 1/4| \ge \varepsilon$.

See also [Bistability of the reduced equation for autophosphorylation at a single site](autophosphorylation-at-a-single-site/bistability-of-the-reduced-equation.md), [Cusp bifurcations in autophosphorylation at a single site](autophosphorylation-at-a-single-site/cusp-bifurcations.md), [Bistability of the mass-action system for autophosphorylation at a single site](autophosphorylation-at-a-single-site/bistability-of-the-mass-action-system.md) and [Steady states of autophosphorylation at a single site with an external kinase](autophosphorylation-at-a-single-site/steady-states-with-an-external-kinase.md).

## Remarks

So the reactions $2X \to X + Y$ and $X + Y \to 2Y$, with no external kinase, are enough to make the scalar equation for a single phosphorylation site bistable, which is impossible for the same site under ordinary Michaelis–Menten kinase and phosphatase action: for positive parameters every steady state in $[0, A]$ has $0 < y < A$, and there is at most one, by [Steady state of the modification cycle](../enzyme-kinetics/goldbeter-koshland-ultrasensitivity/steady-state-iff.md) and [Uniqueness of the steady state](../enzyme-kinetics/goldbeter-koshland-ultrasensitivity/eq-goldbeter-koshland.md).

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 2 (basic model and its reduction) and Section 3 (Theorems 1 and 2) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The parameter values and the results at them are derived here.
