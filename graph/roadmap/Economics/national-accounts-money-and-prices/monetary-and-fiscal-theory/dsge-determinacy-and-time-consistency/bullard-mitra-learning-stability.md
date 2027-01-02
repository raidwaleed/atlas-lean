# Bullard-Mitra E-stability of Taylor rules

In the New Keynesian model with a contemporaneous-data Taylor rule, the minimum-state-variable equilibrium is E-stable exactly when the rule satisfies the Taylor principle, which is also the condition for determinacy. E-stability is the local criterion used for learnability by least squares; actual convergence also needs conditions on noise, excitation and stability, as on the page on least-squares learning. Under such conditions the equilibrium is learnable by least squares exactly when the rule satisfies the Taylor principle.

**Setting.** With $\sigma,\kappa>0$, $\beta\in(0,1)$, rule coefficients $\phi_\pi,\phi_x\ge0$, and a stationary AR(1) shock $r_t=\rho r_{t-1}+e_t$ with $|\rho|<1$,

$$
x_t=\mathbb{E}_tx_{t+1}-\sigma^{-1}\left(i_t-\mathbb{E}_t\pi_{t+1}\right)+r_t,\quad \pi_t=\kappa x_t+\beta\,\mathbb{E}_t\pi_{t+1},\quad i_t=\phi_\pi\pi_t+\phi_xx_t .
$$

Agents use perceived laws $(x_t,\pi_t)^{\top}=b+c\,r_t$; the map $T(b,c)$ to the implied actual law has the minimum-state-variable solution as a fixed point, which is *E-stable* if all eigenvalues of $DT-I$ there have negative real parts. Assume $\kappa(\phi_\pi-1)+(1-\beta)\phi_x\neq0$ and that $I-\rho A$ is nonsingular for the matrix $A$ in the Expansion, so that this solution exists and is unique.

**Theorem (Bullard and Mitra 2002).** The minimum-state-variable equilibrium is E-stable iff

$$
\kappa(\phi_\pi-1)+(1-\beta)\phi_x>0,
$$

which is also the condition for a [determinate equilibrium](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/taylor-principle-for-new-keynesian-determinacy.md).

**Learning by least squares.** Let the shock be nondegenerate, so that the regressors $1$ and $r_t$ have limiting second moments of full rank, and let agents use the recursion of the [page on least-squares learning](marcet-sargent-least-squares-learning.md). If the inequality holds, beliefs converge almost surely to the minimum-state-variable solution under the conditions there: the recursion follows its differential equation, beliefs and moments are kept in a compact part of the domain of attraction, and there are only finitely many resets. If the reverse strict inequality holds, they converge to it with probability zero, provided that the noise excites the unstable direction in the sense required there. Without this provision the second half can fail: beliefs that fit the data perfectly stay where they are.

## Expansion

- Write the model as $y_t=A\,\mathbb{E}_ty_{t+1}+Br_t$ with $A=\frac{1}{\sigma+\phi_x+\kappa\phi_\pi}\begin{pmatrix}\sigma&1-\beta\phi_\pi\\ \sigma\kappa&\kappa+\beta(\sigma+\phi_x)\end{pmatrix}$.
- The constant-term T-map has derivative $A$ and the slope T-map has derivative $\rho A$; E-stability requires eigenvalues of $A-I$ and $\rho A-I$ to have negative real parts.
- Compute $\det(I-A)$ and $\operatorname{tr}(I-A)$; positivity of both reduces to the displayed inequality, and the $\rho A$ condition then follows for $|\rho|<1$.
- For learning, the linearized differential equation has the eigenvalues of $A-I$ and $\rho A-I$, and besides them only $-1$, from the moments. Since $\det(I-A)=\frac{\kappa(\phi_\pi-1)+(1-\beta)\phi_x}{\sigma+\phi_x+\kappa\phi_\pi}$, under the reverse strict inequality $A-I$ has a negative determinant and so a positive eigenvalue.

## Depends on

- [Taylor principle for determinacy in the New Keynesian model](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/taylor-principle-for-new-keynesian-determinacy.md)

## Proof depends on

- [Marcet-Sargent convergence of least-squares learning](marcet-sargent-least-squares-learning.md)

## Sources

- James Bullard and Kaushik Mitra, Learning about monetary policy rules, Journal of Monetary Economics 49(6), 1105-1129, 2002: [doi:10.1016/s0304-3932(02)00144-7](https://doi.org/10.1016/s0304-3932(02)00144-7)
