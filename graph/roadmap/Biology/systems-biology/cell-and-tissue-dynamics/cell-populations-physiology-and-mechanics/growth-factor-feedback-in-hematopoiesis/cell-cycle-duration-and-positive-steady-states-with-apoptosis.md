# Cell-cycle duration and positive steady states of the stem cell–growth factor delay model with apoptosis

Let the numbers $\delta\ge0$, $\mu>0$, $k>0$, $\gamma>0$ and $\tau\ge0$ and the functions $g$, $f$ and $\beta$ be [admissible parameters](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) of the [stem cell–growth factor delay model](solutions-of-the-stem-cell-growth-factor-delay-model.md). A *steady state* is a triple $(Q,M,E)$ of real numbers for which the constant functions with these values form a solution; in particular $Q,M,E\ge0$. Write $g'(0)$ for the right derivative of $g$ at $0$, and $\beta_0=\beta(0,f(0)/k)$. Let

$$
\tau_{\max}=\frac{1}{\gamma}\ln\!\left(\frac{2\beta_0}{\delta+g'(0)+\beta_0}\right)
$$

be the [maximal cell-cycle duration](maximal-cell-cycle-duration-in-the-stem-cell-growth-factor-delay-model.md).

1. There is a steady state $(Q,M,E)$ with $Q>0$ if and only if $\delta+g'(0)<\beta_0$ and $\tau<\tau_{\max}$.
2. If there is a steady state $(Q,M,E)$ with $Q>0$, then $\tau<\ln 2/\gamma$.

See [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model without apoptosis](cell-cycle-duration-and-positive-steady-states-without-apoptosis.md) for $\gamma=0$. See [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md) for the uniqueness of the steady state with $Q>0$. See [Dependence of the positive steady state of the stem cell–growth factor delay model on the cell-cycle duration](dependence-of-the-positive-steady-state-on-the-cell-cycle-duration.md) for its variation with $\tau$.

## Proof sketch

Put $s=\delta+g'(0)$; then $s\ge0$ and $\beta_0>0$. By the [Criterion for a positive steady state in the stem cell–growth factor delay model](criterion-for-a-positive-steady-state-in-the-stem-cell-growth-factor-delay-model.md), a steady state with $Q>0$ exists if and only if $s<(2e^{-\gamma\tau}-1)\beta_0$. This inequality implies $s<\beta_0$, since $2e^{-\gamma\tau}-1\le1$, and it is equivalent to $e^{\gamma\tau}(s+\beta_0)<2\beta_0$, that is, to $\tau<\tau_{\max}$. Finally $2\beta_0/(s+\beta_0)\le2$ gives $\tau_{\max}\le\ln2/\gamma$.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
