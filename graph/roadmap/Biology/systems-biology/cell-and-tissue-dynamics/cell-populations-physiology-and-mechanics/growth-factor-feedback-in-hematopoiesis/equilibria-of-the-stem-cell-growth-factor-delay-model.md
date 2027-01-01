# Equilibria of the stem cell–growth factor delay model of hematopoiesis

Let the numbers $\delta\ge0$, $\mu>0$, $k>0$, $\gamma\ge0$ and $\tau\ge0$ and the functions $g$, $f$ and $\beta$ be [admissible parameters](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) of the [stem cell–growth factor delay model](solutions-of-the-stem-cell-growth-factor-delay-model.md). A *steady state* is a triple $(Q,M,E)$ of real numbers for which the constant functions with these values form a solution; in particular $Q,M,E\ge0$. Write $g'(0)$ for the right derivative of $g$ at $0$, and $\beta_0=\beta(0,f(0)/k)$.

Suppose that

$$
\delta+g'(0)<(2e^{-\gamma\tau}-1)\,\beta_0 .
$$

Then the equation

$$
\left(2e^{-\gamma\tau}-1\right)\beta\!\left(Q,\tfrac{1}{k}f\!\left(\tfrac{1}{\mu}g(Q)\right)\right)=\delta+\frac{g(Q)}{Q}
$$

has exactly one root $Q^*>0$, and there are exactly two steady states: the trivial one $(0,0,f(0)/k)$ and the positive one $(Q^*,M^*,E^*)$ with $M^*=g(Q^*)/\mu$ and $E^*=f(M^*)/k$.

See [Parameters with only the trivial steady state in the stem cell–growth factor delay model](parameters-with-only-the-trivial-steady-state-in-the-stem-cell-growth-factor-delay-model.md) for the parameters with $\delta+g'(0)\ge(2e^{-\gamma\tau}-1)\beta_0$. See [Criterion for a positive steady state in the stem cell–growth factor delay model](criterion-for-a-positive-steady-state-in-the-stem-cell-growth-factor-delay-model.md) for the necessity of the inequality. See [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model with apoptosis](cell-cycle-duration-and-positive-steady-states-with-apoptosis.md) and [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model without apoptosis](cell-cycle-duration-and-positive-steady-states-without-apoptosis.md) for the condition in terms of $\tau$. See [Stability of the trivial steady state of the stem cell–growth factor delay model](stability-of-the-trivial-steady-state-of-the-stem-cell-growth-factor-delay-model.md), [Dependence of the positive steady state of the stem cell–growth factor delay model on the cell-cycle duration](dependence-of-the-positive-steady-state-on-the-cell-cycle-duration.md) and [Conditions for bounded solutions of the stem cell–growth factor delay model](conditions-for-bounded-solutions-of-the-stem-cell-growth-factor-delay-model.md) for further properties of the model, and [Inequalities for the differentiation flux in the stem cell–growth factor delay model](inequalities-for-the-differentiation-flux-in-the-stem-cell-growth-factor-delay-model.md) for the sign of $M^*$ and of $g'(Q^*)$.

## Proof sketch

At a steady state with $Q>0$ the equations for $M$ and $E$ give $M=g(Q)/\mu$ and $E=f(M)/k$, and the equation for $Q$, divided by $Q$, becomes $(2e^{-\gamma\tau}-1)\,\widetilde\beta(Q)=\delta+g(Q)/Q$ with $\widetilde\beta(Q)=\beta\big(Q,f(g(Q)/\mu)/k\big)$. The function $\widetilde\beta$ is continuous and strictly decreasing on $[0,\infty)$ from $\widetilde\beta(0)=\beta_0$, since $g$ is nondecreasing, $f$ is nonincreasing, and $\beta(Q,E)$ is nondecreasing in $E$ and strictly decreasing in $Q$ for $E>0$. It tends to $0$ at infinity by the last condition on admissible parameters. The right-hand side is continuous, positive and nondecreasing on $(0,\infty)$ and tends to $\delta+g'(0)$ as $Q\to0^+$. Under the assumption the factor $2e^{-\gamma\tau}-1$ is positive, so the two sides are equal at exactly one $Q^*>0$. A steady state with $Q=0$ has $M=0$ and $E=f(0)/k$.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
