# Criterion for a positive steady state in the stem cell–growth factor delay model

Let the numbers $\delta\ge0$, $\mu>0$, $k>0$, $\gamma\ge0$ and $\tau\ge0$ and the functions $g$, $f$ and $\beta$ be [admissible parameters](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) of the [stem cell–growth factor delay model](solutions-of-the-stem-cell-growth-factor-delay-model.md). A *steady state* is a triple $(Q,M,E)$ of real numbers for which the constant functions with these values form a solution; in particular $Q,M,E\ge0$. Write $g'(0)$ for the right derivative of $g$ at $0$, and $\beta_0=\beta(0,f(0)/k)$.

There is a steady state $(Q,M,E)$ with $Q>0$ if and only if

$$
\delta+g'(0)<(2e^{-\gamma\tau}-1)\,\beta_0 .
$$

See [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md) for the uniqueness of this steady state and the equation for $Q$.

## Proof sketch

Put $c=2e^{-\gamma\tau}-1$ and $\widetilde\beta(Q)=\beta\big(Q,f(g(Q)/\mu)/k\big)$. A number $Q>0$ belongs to a steady state if and only if $c\,\widetilde\beta(Q)=\delta+g(Q)/Q$.

Let $Q>0$ be such a number. The right-hand side is positive and $\widetilde\beta(Q)\ge0$, hence $c>0$. As $\widetilde\beta$ is strictly decreasing on $[0,\infty)$ with $\widetilde\beta(0)=\beta_0$, and $g(Q)/Q\ge g'(0)$, it follows that $c\,\beta_0>c\,\widetilde\beta(Q)=\delta+g(Q)/Q\ge\delta+g'(0)$.

Conversely, suppose that the inequality holds. The function $F(Q)=c\,\widetilde\beta(Q)-\delta-g(Q)/Q$ is continuous on $(0,\infty)$ and tends to $c\,\beta_0-\delta-g'(0)>0$ as $Q\to0^+$. For $Q\ge1$, $g(Q)/Q\ge g(1)>0$, while $\widetilde\beta(Q)\to0$ as $Q\to\infty$, so $F(Q)<0$ for all large $Q$. By the intermediate value theorem $F$ has a zero in $(0,\infty)$.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
