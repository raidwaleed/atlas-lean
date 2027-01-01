# Solutions of the stem cell–growth factor delay model of hematopoiesis

Let $\delta,\mu,k,\gamma,\tau$ be real numbers, and let $g,f:\mathbb R\to\mathbb R$ and $\beta:\mathbb R^2\to\mathbb R$ be functions. A triple $(Q,M,E)$ of functions $\mathbb R\to\mathbb R$ is called a *solution* of the stem cell–growth factor delay model with these parameters when

- $Q$, $M$ and $E$ are continuous on $[-\tau,\infty)$;
- $Q(t)\ge0$, $M(t)\ge0$ and $E(t)\ge0$ for every $t\ge-\tau$;
- for every $t\ge0$ the right derivatives of $Q$, $M$ and $E$ at $t$ exist and satisfy

$$
\begin{aligned}
Q'(t) &= -\delta Q(t) - g(Q(t)) - \beta(Q(t),E(t))\,Q(t) + 2e^{-\gamma\tau}\beta(Q(t-\tau),E(t-\tau))\,Q(t-\tau),\\
M'(t) &= -\mu M(t) + g(Q(t)),\\
E'(t) &= -kE(t) + f(M(t)).
\end{aligned}
$$

For $\tau\ge0$ the restrictions of $Q$, $M$ and $E$ to $[-\tau,0]$ are the *history* of the solution, and the values at times $t<-\tau$ are free.

See [Admissible parameters of the stem cell–growth factor delay model](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) for the conditions on the parameters. See [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md) for the constant solutions.

## Remarks

The source's claims beyond the statement above. Here $Q(t)$ is the population of quiescent hematopoietic stem cells, $M(t)$ the population of circulating mature blood cells and $E(t)$ the concentration of the growth factor. The rate $\delta$ is the death rate of quiescent cells, $\mu$ the clearance rate of mature cells, $k$ the degradation rate of the growth factor, $g$ the differentiation flux, $f$ the feedback of the mature cells on the growth factor and $\beta$ the rate at which quiescent cells re-enter the cell cycle. Proliferating stem cells divide after a cell cycle of duration $\tau$ and die by apoptosis at rate $\gamma$ during the cycle. The equation for the proliferating cells decouples from the three equations above. The definition above asks for nonnegative values; see [Conditions for bounded solutions of the stem cell–growth factor delay model](conditions-for-bounded-solutions-of-the-stem-cell-growth-factor-delay-model.md) for solutions with a nonnegative history.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
