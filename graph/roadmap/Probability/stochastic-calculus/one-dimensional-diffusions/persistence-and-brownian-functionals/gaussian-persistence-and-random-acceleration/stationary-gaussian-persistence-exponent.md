# Persistence exponent of a real process

Let $(X_t)_{t\ge0}$ be a real process on a probability space, and for $T\ge0$ let $P_X(T)\in[0,1]$ be its [persistence probability](persistence-probability.md) on $[0,T]$, the probability that $X_t\le0$ for every $t\in[0,T]$. An element $\theta$ of $[0,\infty]$ is called the **persistence exponent** of $X$ when

$$
\lim_{T\to\infty}\frac{-\ln P_X(T)}{T}=\theta,
$$

where $-\ln0=\infty$. If this limit does not exist in $[0,\infty]$, then $X$ has no persistence exponent.

See [Slepian's comparison inequality and existence of the persistence exponent](slepian-comparison-inequality-for-gaussian-persistence.md) for a condition under which the limit exists.

## Remarks

The usual setting is that of a centered stationary Gaussian process with continuous paths and variance one. In that setting $X$ and $-X$ have the same persistence probabilities, by the [sign symmetry of persistence for centered Gaussian processes with continuous paths](gaussian-persistence-sign-symmetry.md), so the paths that stay nonnegative on $[0,T]$ give the same exponent as those that stay nonpositive. For a general process, the exponential decay rate of the probability that $X_t\ge0$ for every $t\in[0,T]$, when it exists, is the persistence exponent of $-X$. This is not part of the definition.

For fractional Brownian motion and other self-similar processes, the same name is also used for the exponent $\theta$ of a power law $T^{-\theta+o(1)}$, the decay in $T$ of the probability that the process stays below a fixed positive level on $[0,T]$; see [Persistence exponents for fractional Brownian motion and non-Markovian Gaussian fields](persistence-for-fractional-brownian-motion-and-diffusion-equation.md). That exponent is taken with $\ln T$ in place of $T$, and it is not the one defined here. This is not part of the definition.

## Sources

- A. J. Bray, S. N. Majumdar, and G. Schehr, *Persistence and first-passage properties in nonequilibrium systems*, Adv. Phys. 62(3) (2013), 225–361, Section 2, [Taylor & Francis](https://doi.org/10.1080/00018732.2013.803819).
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Section 2, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
