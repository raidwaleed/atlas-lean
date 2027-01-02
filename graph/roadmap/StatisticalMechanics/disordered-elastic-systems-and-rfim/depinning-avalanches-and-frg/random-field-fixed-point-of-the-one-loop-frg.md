# Random-field fixed point of the one-loop functional RG

Integrating the one-loop fixed-point equation over $u > 0$ leaves two cases: a force correlator with vanishing integral, as for random-bond disorder, or the random-field roughness exponent $\zeta = \varepsilon/3$, for which the fixed point is explicit.

Write the fixed-point equation of the [one-loop flow of the force correlator with rescaling](one-loop-functional-rg-flow-equation.md), at $\varepsilon = 4 - d$ and roughness exponent $\zeta$, as

$$
0 = (\varepsilon - 2\zeta)\, \tilde\Delta(u) + \zeta u\, \tilde\Delta'(u) - \partial_u^2\, \frac12 \bigl[\tilde\Delta(u) - \tilde\Delta(0)\bigr]^2.
$$

**Theorem (Wiese).**

1. (Rescaling.) If $\tilde\Delta$ solves the fixed-point equation for $u \ne 0$, then so does $\tilde\Delta_\kappa(u) := \kappa^{-2}\, \tilde\Delta(\kappa u)$ for every $\kappa > 0$.

2. (The two cases.) Let $\tilde\Delta : \mathbb R \to \mathbb R$ be even and continuous, twice continuously differentiable on $(0, \infty)$ with a finite limit $\tilde\Delta'(0^+)$, and integrable on $(0, \infty)$, with $u\, \tilde\Delta(u) \to 0$ and $\tilde\Delta'(u) \to 0$ as $u \to \infty$. If $\tilde\Delta$ solves the fixed-point equation for $u > 0$, then

    $$(\varepsilon - 3\zeta) \int_0^\infty \tilde\Delta(u)\, du = 0,$$

    so that either $\int_0^\infty \tilde\Delta(u)\, du = 0$ or $\zeta = \varepsilon/3$.

3. (The random-field fixed point.) For $\zeta = \varepsilon/3$, let $y(u) \in (0, 1]$ solve

    $$y(u) - \ln y(u) = 1 + \frac{u^2}{2}, \qquad u \in \mathbb R.$$

    Then $\tilde\Delta(u) = \frac{\varepsilon}{3}\, y(u)$ solves the fixed-point equation for $u \ne 0$, with $\tilde\Delta(0) = \frac{\varepsilon}{3}$.

## Depends on

- [One-loop functional RG flow equation for the disorder correlator](one-loop-functional-rg-flow-equation.md)

## Proof depends on

- [One-loop functional RG flow equation for the disorder correlator](one-loop-functional-rg-flow-equation.md): the fixed-point equation, integrated over $u > 0$ and, for $\zeta = \varepsilon/3$, written as a total derivative

## Background

- [Random-bond and random-field disorder correlators](../elastic-interfaces-and-imry-ma/random-bond-and-random-field-correlators.md): the random-bond force correlator has zero integral, and the random-field one a positive integral

## Remarks

The source's claims beyond the statement above. It first treats unbounded $u$, such as an interface's position; there the fixed point fails to be unique (§2.5). One solution can be found analytically, by integrating Eq. (79) between 0 and $\infty$ on the assumption that $\tilde\Delta(u)$ has at $u = 0$ a cusp and nothing more singular (§2.6). The integrated equation can hold in two ways: the integral is zero, as it is for random-bond (RB) disorder, or $\zeta_{\mathrm{RF}} = \frac{\varepsilon}{3}$, the value at $N = 1$ of the exponent (22) that a Flory argument predicts. Eq. (81) stays valid at every order in $\varepsilon$ provided $\Delta(u)$ is obtained from $R(u)$ by differentiating twice, so that the terms added at two loops and beyond are total derivatives without exception, like the final term of Eq. (79) (§2.6, (82)–(83)). For random-field and random-bond disorder, the largest $\zeta$ is the value in Eq. (83), for which $\tilde\Delta(u)$ never crosses zero, and the next $\zeta$ below it is $\zeta_{\mathrm{RB}} = 0.208298\varepsilon$ (§2.7, (90)), found by a numerical study of (79), the fixed-point equation (§2.7).

Limits of these claims. The largest value is the random-field one: for $\varepsilon > 0$, the fixed point of item 3 is positive everywhere, so its integral is positive, while that of a random-bond correlator is zero. Only the next value is for random-bond disorder. It comes from the numerical study, not from item 2, whose equation holds for every $\zeta$ when the integral is zero.

## Sources

- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648): §2.5, (79)–(80), and §2.6, (81)–(88), with figure 6 (left) (not read; unverified). Section and equation numbers are those of [arXiv:2102.01215v3](https://arxiv.org/abs/2102.01215v3), the version whose arXiv listing gives this journal reference; the published text was not read. The source derives (88) from $\tilde\Delta = \frac{\varepsilon}{3} y$, (84), through $u y(u) + [y(0) - y(u)]\, y'(u) = 0$, (86), and the normalization $y(0) = 1$ by (80); it states the integration by parts under an assumption that item 2 makes precise.
