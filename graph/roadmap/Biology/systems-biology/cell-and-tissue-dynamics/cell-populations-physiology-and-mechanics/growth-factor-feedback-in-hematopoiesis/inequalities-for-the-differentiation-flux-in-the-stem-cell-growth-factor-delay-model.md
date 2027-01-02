# Inequalities for the differentiation flux in the stem cell–growth factor delay model

Let $g$ be the differentiation flux of [admissible parameters](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) of the stem cell–growth factor delay model: $g$ is continuously differentiable on $[0,\infty)$, $g(0)=0$, $g(Q)>0$ for every $Q>0$, and $Q\mapsto g(Q)/Q$ is nondecreasing on $(0,\infty)$. Write $g'(0)$ for the right derivative of $g$ at $0$. Then

$$
0\le g'(0)\le\frac{g(Q)}{Q}\le g'(Q)\qquad\text{for every }Q>0,
$$

and $g(Q)\to\infty$ as $Q\to\infty$. If $(Q^*,M^*,E^*)$ is a steady state of the model with $Q^*>0$, then $M^*=g(Q^*)/\mu>0$ and $g'(Q^*)\ge g(Q^*)/Q^*>0$.

## Expansion

The quotient $g(Q)/Q$ is nondecreasing and tends to $g'(0)$ as $Q\to0^+$, which gives the first two inequalities. Its derivative $\big(g'(Q)-g(Q)/Q\big)/Q$ is nonnegative, which gives the third. For $Q\ge1$ one has $g(Q)\ge g(1)\,Q$ with $g(1)>0$, so $g(Q)\to\infty$. The equation for $M$ gives $M^*=g(Q^*)/\mu$ at a steady state.

## Depends on

- [Admissible parameters of the stem cell–growth factor delay model](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md)
- [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md)

## Proof depends on

None.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
