# Parameters with only the trivial steady state in the stem cell–growth factor delay model

Let the numbers $\delta\ge0$, $\mu>0$, $k>0$, $\gamma\ge0$ and $\tau\ge0$ and the functions $g$, $f$ and $\beta$ be [admissible parameters](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) of the [stem cell–growth factor delay model](solutions-of-the-stem-cell-growth-factor-delay-model.md). A *steady state* is a triple $(Q,M,E)$ of real numbers for which the constant functions with these values form a solution; in particular $Q,M,E\ge0$. Write $g'(0)$ for the right derivative of $g$ at $0$, and $\beta_0=\beta(0,f(0)/k)$.

If

$$
\delta+g'(0)\ge(2e^{-\gamma\tau}-1)\,\beta_0 ,
$$

then a triple $(Q,M,E)$ is a steady state if and only if $Q=0$, $M=0$ and $E=f(0)/k$. The trivial steady state $(0,0,f(0)/k)$ is thus the only one, also when the two sides of the inequality are equal.

See [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md) for the opposite strict inequality. See [Stability of the trivial steady state of the stem cell–growth factor delay model](stability-of-the-trivial-steady-state-of-the-stem-cell-growth-factor-delay-model.md) for the solutions near the trivial steady state.

## Remarks

The source's claims beyond the statement above. In the trivial steady state the stem cells are extinct and the growth factor is saturated.

## Proof sketch

A steady state with $Q=0$ has $\mu M=g(0)=0$ and $kE=f(M)=f(0)$, and the triple $(0,0,f(0)/k)$ satisfies the three equations. There is no steady state with $Q>0$ by the [Criterion for a positive steady state in the stem cell–growth factor delay model](criterion-for-a-positive-steady-state-in-the-stem-cell-growth-factor-delay-model.md).

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
