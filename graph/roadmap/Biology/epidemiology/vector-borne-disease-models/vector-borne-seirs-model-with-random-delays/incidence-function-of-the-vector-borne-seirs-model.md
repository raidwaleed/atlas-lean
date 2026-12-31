# Incidence function of the vector-borne SEIRS model

A function $G : \mathbb{R} \to \mathbb{R}$ is called an *incidence function* if

1. $G(0) = 0$;
2. $G$ is strictly increasing, $C^2$ and strictly concave on $[0, \infty)$;
3. $G(x)$ has a finite limit as $x \to \infty$;
4. $G(x) \le x$ for every $x \ge 0$;
5. $\left(\frac{G(x)}{x} - \frac{G(y)}{y}\right)(G(x) - G(y)) \le 0$ for all $x, y > 0$.

See [Positive solution of the vector-borne SEIRS model with random delays](positive-solution-of-the-vector-borne-seirs-model-with-random-delays.md) for the equations in which $G$ occurs.

See [Saturated incidence function in the vector-borne SEIRS model](saturated-incidence-function-in-the-vector-borne-seirs-model.md).

## Remarks

The source's claims beyond the statement above. An example is $G(x) = x/(1 + \theta x)$ for $x \ge 0$ and $G(x) = 0$ for $x < 0$, with $\theta > 0$.

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 (model and Assumption 2.1, Definition 2.1), <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version.
