# Invasion-rate classification of the stochastic nutrient–phytoplankton–zooplankton model

**Model.** Let $X,Y,Z\ge0$ be the densities of a limiting nutrient, phytoplankton and herbivorous zooplankton. They solve

$$
\begin{aligned}
dX&=\bigl[\Lambda-F_1(X,Y)XY-\alpha_1X+\alpha_4Y+\alpha_5Z\bigr]dt+\sigma_1X\,dW_1,\\
dY&=\bigl[F_1(X,Y)XY-F_2(Y,Z)YZ-\alpha_2Y\bigr]dt+\sigma_2Y\,dW_2,\\
dZ&=\bigl[F_2(Y,Z)YZ-\alpha_3Z\bigr]dt+\sigma_3Z\,dW_3,
\end{aligned}
$$

where $W_1,W_2,W_3$ are independent standard Brownian motions, adapted to a complete right-continuous filtration, whose joint increments after each time are independent of the past up to that time. The assumptions are as follows.

- The nutrient input and the nutrient washout are positive: $\Lambda>0$ and $\alpha_1>0$.
- The recycling rates are nonnegative and smaller than the loss rates of the plankton: $0\le\alpha_4<\alpha_2$ and $0\le\alpha_5<\alpha_3$.
- The noise coefficients $\sigma_1,\sigma_2,\sigma_3$ are nonzero; the remarks say what holds without this.
- The functional responses $F_1,F_2:[0,\infty)^2\to\mathbb R$ satisfy $|F_i|\le L$ for a constant $L>0$, and the functions $(u,v)\mapsto F_i(u,v)u$ are Lipschitz with constant $L$ for the Euclidean norm.
- The function $u\mapsto F_1(u,0)u$ is nondecreasing on $[0,\infty)$.

**Solutions.** From every initial value in $[0,\infty)^3$ there is a global solution with continuous paths that stays in $[0,\infty)^3$, and it is unique up to a set of probability zero for the given Brownian motions. Almost surely $X(t)>0$ for all $t>0$, and a plankton population that is absent at time $0$ stays absent. The solutions form a Feller–Markov process, with transition laws $P_t(\mathbf s,\cdot)$.

**Invasion rates.** There is a unique invariant probability measure $\mu_1$ on the set of the states with $Y=Z=0$. The nutrient density has under $\mu_1$ the inverse Gamma distribution with shape $1+2\alpha_1/\sigma_1^2$ and scale $2\Lambda/\sigma_1^2$. The integral in

$$
\lambda_1=\int F_1(x,0)\,x\,d\mu_1-\alpha_2-\frac{\sigma_2^2}2
$$

converges, and $\lambda_1=a\Lambda/\alpha_1-\alpha_2-\sigma_2^2/2$ when $F_1$ is a constant $a$. If $\lambda_1>0$, there is a unique invariant probability measure $\mu_{12}$ on the set of the states with $X,Y>0$ and $Z=0$, and the integral in

$$
\lambda_2=\int F_2(y,0)\,y\,d\mu_{12}-\alpha_3-\frac{\sigma_3^2}2
$$

converges.

**Classification.** For every initial value $\mathbf s\in(0,\infty)^3$:

1. if $\lambda_1<0$, then almost surely $\dfrac{\ln Y(t)}t\to\lambda_1$ and $\dfrac{\ln Z(t)}t\to-\alpha_3-\dfrac{\sigma_3^2}2$ as $t\to\infty$;
2. if $\lambda_1>0>\lambda_2$, then almost surely $\dfrac{\ln Z(t)}t\to\lambda_2$, and the normalized occupation measures $\frac1t\int_0^t\delta_{(X(r),Y(r))}\,dr$, where $\delta_a$ is the unit mass at $a$, converge weakly to the law of $(X,Y)$ under $\mu_{12}$ as $t\to\infty$;
3. if $\lambda_1>0$ and $\lambda_2>0$, then there is a unique invariant probability measure $\mu^\circ$ on $(0,\infty)^3$, and there is a number $q_0>1$, the same for all $\mathbf s$, such that for all $1\le q<q_0$

$$
\lim_{t\to\infty}t^{q-1}\,\bigl\|P_t(\mathbf s,\cdot)-\mu^\circ\bigr\|_{TV}=0,
$$

where $\|\cdot\|_{TV}$ is the total variation norm.

## Remarks

The number $\lambda_1$ is the average logarithmic growth rate of a rare phytoplankton population when the nutrient has its stationary law without plankton: the average of $F_1(x,0)x-\alpha_2$, corrected by the Itô term $-\sigma_2^2/2$. The number $\lambda_2$ is the same quantity for rare zooplankton when nutrient and phytoplankton have the law $\mu_{12}$. In case 1 both plankton populations die out. In case 2 the zooplankton dies out, and the phytoplankton persists in the sense that the occupation measures converge to a law with $Y>0$.

With $F_1\equiv a$, $F_2\equiv b$ this is the classical Lotka–Volterra-type nutrient–plankton chain.

The conditions $\alpha_1>0$ and $\sigma_1,\sigma_2,\sigma_3\ne0$ are not needed for the solutions. With the other assumptions above, for $\alpha_1\ge0$ and for all real $\sigma_1,\sigma_2,\sigma_3$, zero included: for every initial value in $[0,\infty)^3$ there is a unique global solution that stays in $[0,\infty)^3$, with $X(t)>0$ for $t>0$, and it is a Feller–Markov process. The reason is that the coefficients are locally Lipschitz; along a solution $Y$ and $Z$ solve linear homogeneous equations with adapted coefficients, so they stay nonnegative, and $X$ solves a linear equation with adapted coefficients and the positive input $\Lambda+\alpha_4Y+\alpha_5Z$; and the uptake terms cancel in $X+Y+Z$, whose drift is at most $\Lambda$. The statements on $\mu_1$ and $\lambda_1$ before the condition $\lambda_1>0$ hold for $\alpha_1>0$, $\sigma_1\ne0$ and all real $\sigma_2,\sigma_3$, since the states with $Y=Z=0$ involve neither $\sigma_2$ nor $\sigma_3$, except for the term $-\sigma_2^2/2$ in $\lambda_1$. For $\alpha_1=0$ and $\sigma_1\ne0$ the law $\mu_1$ also exists and is unique: it is the inverse Gamma distribution with shape $1$ and scale $2\Lambda/\sigma_1^2$. Its mean is infinite, so the integral in $\lambda_1$ can diverge, as it does for a constant $F_1\equiv a>0$. For $\sigma_1=0$ and $\alpha_1>0$ the law $\mu_1$ is the point mass at $X=\Lambda/\alpha_1$, and the statements on $\lambda_1$ hold too. For $\alpha_1>0$ and $\sigma_1,\sigma_2\ne0$ the statements on $\mu_{12}$ and $\lambda_2$ also hold for $\sigma_3=0$, since the states with $Z=0$ do not involve $\sigma_3$. Case 1 of the classification also holds for $\alpha_1\ge0$, $\sigma_1\ne0$ and all real $\sigma_2,\sigma_3$, and for $\alpha_1>0$, $\sigma_1=0$, $\sigma_2\ne0$ and every real $\sigma_3$, with the law $\mu_1$ just described: if $\lambda_1<0$, then for every initial value in $(0,\infty)^3$ almost surely $\frac{\ln Y(t)}t\to\lambda_1$ and $\frac{\ln Z(t)}t\to-\alpha_3-\frac{\sigma_3^2}2$ (both plankton die out). This is derived here: $X+Y+Z$ returns to a bounded set after every time, and from there $Y$ and $Z$ become small with a probability bounded below. Then, with probability at least $\frac12$, $X$ stays close to the process without plankton, whose time averages give both limits.

These remarks are not part of the formal statement.

## Proof sketch

$\lambda_1$ is the long-run per-capita growth rate of a rare phytoplankton population living on the nutrient at its own stochastic equilibrium, corrected by the Itô term $-\sigma_2^2/2$; $\lambda_2$ is the same for rare zooplankton invading the nutrient–phytoplankton equilibrium. The signs of these invasion rates decide which species persist, as in general stochastic persistence theory for Kolmogorov systems. The difficulty here is that plankton models have only linear losses (no intraspecific competition terms), so the dissipativity condition of the general theory fails, with or without recycling; the authors therefore build Lyapunov-type functions that give only polynomial, not exponential, moment bounds; this is why convergence to $\mu^\circ$ is stated at a polynomial rate.

## Sources

- Alexandru Hening, Nguyen Trong Hieu, Dang Hai Nguyen and Nhu Ngoc Nguyen, "Stochastic nutrient-plankton models", *Journal of Differential Equations* 376 (2023), 370–405, <https://doi.org/10.1016/j.jde.2023.08.017>. Preprint version: arXiv:2303.07534 (2023), model and Assumption 1.1, definitions of $\lambda_1, \lambda_2$ and Theorems 1.1–1.4 with Proposition 1.1 (Section 1), Lemma 2.2 (inverse Gamma invariant law), <https://doi.org/10.48550/arXiv.2303.07534>.
