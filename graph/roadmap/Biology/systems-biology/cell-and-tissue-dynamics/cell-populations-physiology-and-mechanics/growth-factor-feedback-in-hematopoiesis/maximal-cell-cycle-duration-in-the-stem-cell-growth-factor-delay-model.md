# Maximal cell-cycle duration in the stem cell–growth factor delay model

Let $\delta,\mu,k,\gamma,\tau$ be real numbers, and let $g,f:\mathbb R\to\mathbb R$ and $\beta:\mathbb R^2\to\mathbb R$ be functions, the parameters of the stem cell–growth factor delay model. Put $\beta_0=\beta(0,f(0)/k)$, and let $g'(0)$ be the right derivative of $g$ at $0$, or $0$ if $g$ has no right derivative there. The *maximal cell-cycle duration* is

$$
\tau_{\max}=\frac{1}{\gamma}\ln\!\left(\frac{2\beta_0}{\delta+g'(0)+\beta_0}\right).
$$

A quotient with denominator $0$ is read as $0$, the logarithm of a negative number $x$ as $\ln|x|$, and $\ln 0$ as $0$. In particular $\tau_{\max}=0$ when $\gamma=0$. The number $\tau_{\max}$ does not depend on $\mu$ or $\tau$.

See [Solutions of the stem cell–growth factor delay model of hematopoiesis](solutions-of-the-stem-cell-growth-factor-delay-model.md) for the equations of the model. See [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model with apoptosis](cell-cycle-duration-and-positive-steady-states-with-apoptosis.md) for the meaning of $\tau_{\max}$ when $\gamma>0$, and [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model without apoptosis](cell-cycle-duration-and-positive-steady-states-without-apoptosis.md) for the case $\gamma=0$.

## Remarks

The source's claims beyond the statement above. For $\gamma=0$ and $\delta+g'(0)<\beta_0$ one also writes $\tau_{\max}=+\infty$; for admissible parameters a steady state with $Q>0$ then exists for every $\tau\ge0$.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
