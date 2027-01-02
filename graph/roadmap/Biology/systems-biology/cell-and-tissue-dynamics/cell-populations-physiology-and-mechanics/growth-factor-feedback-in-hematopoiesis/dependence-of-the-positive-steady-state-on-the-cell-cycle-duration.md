# Dependence of the positive steady state of the stem cell–growth factor delay model on the cell-cycle duration

Let $\delta,\mu,k,\gamma$ and the functions $g$, $f$ and $\beta$ be admissible parameters of the stem cell–growth factor delay model together with one, and hence with every, cell-cycle duration $\tau\ge0$. Write $g'(0)$ for the right derivative of $g$ at $0$ and $\beta_0=\beta(0,f(0)/k)$. Suppose that $\gamma>0$ and $\delta+g'(0)<\beta_0$, and let

$$
\tau_{\max}=\frac{1}{\gamma}\ln\!\left(\frac{2\beta_0}{\delta+g'(0)+\beta_0}\right)>0 .
$$

For $0\le\tau<\tau_{\max}$ let $(Q^*(\tau),M^*(\tau),E^*(\tau))$ be the steady state with $Q^*(\tau)>0$ of the model with cell-cycle duration $\tau$. Then on $[0,\tau_{\max})$ the functions $Q^*$ and $M^*$ are strictly decreasing and $E^*$ is nondecreasing; if $f$ is strictly decreasing on $[0,\infty)$, then $E^*$ is strictly increasing. Moreover

$$
(Q^*(\tau),M^*(\tau),E^*(\tau))\to(0,0,f(0)/k)\qquad\text{as }\tau\to\tau_{\max}\text{ from below}.
$$

## Expansion

Put $\widetilde\beta(Q)=\beta\big(Q,f(g(Q)/\mu)/k\big)$, which is positive, continuous and strictly decreasing on $[0,\infty)$ with $\widetilde\beta(0)=\beta_0$. The function $R(Q)=(\delta+g(Q)/Q)/\widetilde\beta(Q)$ is continuous and strictly increasing on $(0,\infty)$ and tends to $(\delta+g'(0))/\beta_0$ as $Q\to0^+$. The number $Q^*(\tau)$ solves $R(Q)=2e^{-\gamma\tau}-1$. The right-hand side is strictly decreasing in $\tau$ and tends to $(\delta+g'(0))/\beta_0$ as $\tau\to\tau_{\max}$, which gives the claims on $Q^*$. Those on $M^*=g(Q^*)/\mu$ and $E^*=f(M^*)/k$ follow, since $g$ is strictly increasing and $f$ is nonincreasing on $[0,\infty)$.

## Depends on

- [Solutions of the stem cell–growth factor delay model of hematopoiesis](solutions-of-the-stem-cell-growth-factor-delay-model.md)
- [Admissible parameters of the stem cell–growth factor delay model](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md)
- [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md)
- [Maximal cell-cycle duration in the stem cell–growth factor delay model](maximal-cell-cycle-duration-in-the-stem-cell-growth-factor-delay-model.md)

## Proof depends on

- [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model with apoptosis](cell-cycle-duration-and-positive-steady-states-with-apoptosis.md)

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
