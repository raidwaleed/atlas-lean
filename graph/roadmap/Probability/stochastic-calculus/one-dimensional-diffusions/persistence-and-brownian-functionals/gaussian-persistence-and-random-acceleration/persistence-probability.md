# Persistence probability of a real process

Let $(X_t)_{t\ge0}$ be a family of real-valued functions on a probability space $(\Omega,\mathcal F,\mathbb P)$, for instance a real stochastic process. For a real number $T\ge0$, the **persistence probability** of $X$ on $[0,T]$ is

$$
P_X(T)=\mathbb P\bigl(\{\omega\in\Omega : X_t(\omega)\le0\ \text{for every } t\in[0,T]\}\bigr).
$$

Paths that touch zero are counted. If this set is not measurable, $\mathbb P$ stands for the outer measure, that is, the infimum of $\mathbb P(A)$ over all measurable sets $A$ that contain it.

See [Persistence exponent of a real process](stationary-gaussian-persistence-exponent.md) for the limit of $-\ln P_X(T)/T$ as $T\to\infty$, when it exists in $[0,\infty]$, and [Sign symmetry of persistence for centered Gaussian processes with continuous paths](gaussian-persistence-sign-symmetry.md) for the supremum and infimum forms of $P_X(T)$ for centered Gaussian processes with almost surely continuous paths.

## Sources

- A. J. Bray, S. N. Majumdar, and G. Schehr, *Persistence and first-passage properties in nonequilibrium systems*, Adv. Phys. 62(3) (2013), 225–361, Section 2, [Taylor & Francis](https://doi.org/10.1080/00018732.2013.803819).
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Section 2, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
