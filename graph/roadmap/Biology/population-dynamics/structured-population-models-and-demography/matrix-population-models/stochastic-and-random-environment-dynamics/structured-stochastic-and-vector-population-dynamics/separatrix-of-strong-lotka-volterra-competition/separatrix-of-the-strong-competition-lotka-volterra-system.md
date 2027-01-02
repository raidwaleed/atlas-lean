# Separatrix of the strong-competition Lotka–Volterra system

Consider the nondimensional two-species competition model for a native population $x$ and an invader $y$,

$$
\dot x = x(1 - x - \alpha y), \qquad \dot y = \delta\, y (1 - y - \beta x),
$$

in the strong competition regime $\alpha, \beta > 1$, with relative growth rate $\delta > 0$. Its equilibria in $\mathbb{R}^2_+$ are the unstable node $P_0 = (0,0)$, the stable nodes $P_N = (1,0)$ and $P_I = (0,1)$, and the saddle $P_C = (A,B)$ with

$$
A = \frac{\alpha - 1}{\alpha\beta - 1}, \qquad B = \frac{\beta - 1}{\alpha\beta - 1}.
$$

The system has no limit cycles and every trajectory in $\mathbb{R}^2_+$ converges to an equilibrium. Let $S$ be the stable invariant curve of the saddle $P_C$ (the set of initial states converging to $P_C$) and $\hat S = S \cup \{P_0\}$.

**Theorem.**

1. $S$ is the separatrix between the basins of $P_N$ and $P_I$. $\hat S$ is the graph of a strictly increasing function $y = s(x)$, $x \ge 0$, continuous on $[0, \infty)$ with $s(0) = 0$ and smooth for $x > 0$; for $0 < \delta < 1$, $s(x)$ is asymptotic to a positive multiple of $x^\delta$ as $x \to 0^+$, so $s$ has no finite right derivative at $0$; initial states with $y_0 < s(x_0)$ converge to $P_N$ and those with $y_0 > s(x_0)$ converge to $P_I$. The left branch of $S$ is a heteroclinic connection from $P_0$ to $P_C$.
2. For $x > 0$, $s$ satisfies the integral equation

$$
s(x) = s^*(x) \exp\left( \delta \int_A^x \frac{(\alpha - 1) s(\bar x) - (\beta - 1)\bar x}{\bar x (1 - \bar x - \alpha s(\bar x))}\, d\bar x \right), \qquad s^*(x) = B \left(\frac{x}{A}\right)^{\delta},
$$

and $s^*(A) = s(A) = B$, with $s = s^*$ when $\delta = 1$. (The source's (3) prints the numerator as $(\beta - 1)s(\bar x) - (\alpha - 1)\bar x$; the orbit equation gives the form above, and with the printed one $s = s^*$ does not solve the equation at $\delta = 1$ unless $\alpha = \beta$.)
3. For fixed $x > 0$: $s$ is strictly decreasing in $\alpha$, strictly increasing in $\beta$, and strictly decreasing in $\delta$ for $x < A$ but strictly increasing for $x > A$. (The source's Theorem 1, item 3c, prints the reverse monotonicity in $\delta$; the form here is the one the limits in item 4 force: $s(x) \to B$ as $\delta \to 0$, while as $1/\delta \to 0$, $s(x) \to 0$ for $x < A$ and $s(x) \to \infty$ for $x > A$, as $s^*(x) = B(x/A)^\delta$ also shows.)
4. As $\delta \to 0$, $\hat S \to \{P_0\} \cup \{(x, B) : x > 0\}$, in the pointwise sense of item 3; as $1/\delta \to 0$, $\hat S \to \{P_0\} \cup \{(A, y) : y > 0\}$, in the sense that $s^{-1}(0) = 0$ and $s^{-1}(y) \to A$ for each fixed $y > 0$. Pointwise, for each fixed $x > 0$, $s(x) \to B$ as $\delta \to 0$, and as $1/\delta \to 0$, $s(x) \to 0$ for $x < A$, $s(A) = B$ and $s(x) \to \infty$ for $x > A$.

Consequently, the **precariousness** of a native density $x_0$ (the minimal invader density that drives the system into the basin of $P_I$) equals $s(x_0)$.

## Remarks

The source's claims beyond the statement above. The source also calls $s^*$ a uniform approximation of $s$, without saying on which domain or in which sense.

## Expansion

The tangent to $S$ at the saddle has positive slope $m = (\sqrt{\Delta} - \eta)/(2\alpha(\alpha - 1))$, where $\Delta = \kappa^2 + 4\delta(\alpha-1)(\beta-1)(\alpha\beta-1)$, $\kappa = (\alpha-1) + \delta(\beta-1)$, $\eta = (\alpha-1) - \delta(\beta-1)$. The rectangles $(0,A)\times(0,B)$ and $(A,\infty)\times(B,\infty)$ are negatively invariant and both vector field components have fixed signs there, so the two branches of $S$ stay in them and are graphs of increasing functions. Writing the orbit equation $dy/dx = \delta y (1-y-\beta x)/(x(1-x-\alpha y))$ as a perturbation of the exactly solvable $\delta = 1$ case yields the integral equation; differentiating it in the parameters gives the monotonicity statements.

## Sources

- Artur César Fassoni, Denis Carvalho Braga, "Resilience Analysis for Competing Populations", Bulletin of Mathematical Biology 81 (2019), 3864–3888, <https://doi.org/10.1007/s11538-019-00660-7>. Published version of arXiv:1903.06291, cited next; locators there refer to the arXiv version.
- Artur César Fassoni, Denis de Carvalho Braga, "Resilience Analysis for Competing Populations", arXiv (2019). Theorem 1, Proposition 1, Proposition 2, Lemma 1, Lemma 2, Theorem 2, Lemma 4. <https://doi.org/10.48550/arXiv.1903.06291>
