
# Vanishing spillovers give equality

In the [growth model with copying from leaders](growth-with-copying-from-leaders.md), fix $\varepsilon \in (0, 1)$, and for $\beta > 0$ let $z_m(\beta)$ be the lower end of the support of the equilibrium distribution, given by [the percentile result](equilibrium-percentiles-rise-with-the-ratio-of-elasticity-to-spillovers.md). Then $z_m(\beta) \to 1$ as $\beta \to 0$.

## Proof sketch

Put $a=\varepsilon/\beta$ and $z_m=z_m(\beta)$. The lower-endpoint equation and the uniform bound $0<\alpha(z)\le\alpha_{\max}$ give the following estimate.

$$1 = a \int_{z_m}^1 \frac{z^{-1 - a}}{\alpha(z)}\, dz \ge \frac{a}{\alpha_{\max}} \int_{z_m}^1 z^{-1 - a}\, dz = \frac{z_m^{-a} - 1}{\alpha_{\max}},$$

so

$$z_m \ge (1 + \alpha_{\max})^{-1/a} = (1 + \alpha_{\max})^{-\beta/\varepsilon},$$

which tends to $1$ as $\beta \to 0$; and $z_m < 1$.

## Sources
- J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", *American Economic Review* 92(5):1290–1307, 2002, <https://doi.org/10.1257/000282802762024511> (version read: the typeset journal article): Section IV.A, Proposition 2 (p. 1296), stated there for bounded $\alpha$ with fixed $\varepsilon$; the estimate above is written for this page, from (21).
