# Positive steady state of the Michaelis–Menten Selkov system

Let $\gamma > 1$, $\alpha, \beta > 0$ and $0 < \nu < 1$. The *Michaelis–Menten Selkov system* is

$$\frac{dx}{d\tau} = 1 - \frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)}, \qquad \frac{dy}{d\tau} = \alpha\left[\frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)} - y\right].$$

Here $y^{\gamma}$ is the real power, for $y > 0$.

The system has exactly one steady state with $x > 0$ and $y > 0$, namely

$$(x^*, y^*) = \left(\frac{1 + \beta\nu}{1 - \nu},\, 1\right).$$

See [Stability of the positive steady state of the Michaelis–Menten Selkov system](stability-of-the-positive-steady-state-of-the-michaelis-menten-selkov-system.md) for its stability, and [Late-time asymptotics of the Michaelis–Menten Selkov system](late-time-asymptotics-of-the-michaelis-menten-selkov-system.md) for solutions that leave every bounded set.

## Proof sketch

At a steady state the first equation says that the quotient $x y^{\gamma}/(1 + \nu y^{\gamma}(\beta + x))$ is $1$, and then the second one gives $y = 1$, since $\alpha > 0$. With $y = 1$ the quotient is $1$ if and only if $x = 1 + \nu(\beta + x)$, that is, $x = (1 + \beta\nu)/(1 - \nu)$. This number is positive.

## Sources

- P. Brechmann, A. D. Rendall, "Unbounded solutions of models for glycolysis", Journal of Mathematical Biology (2021), Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4, <https://doi.org/10.1007/s00285-021-01560-y>, PMCID PMC7819955.
