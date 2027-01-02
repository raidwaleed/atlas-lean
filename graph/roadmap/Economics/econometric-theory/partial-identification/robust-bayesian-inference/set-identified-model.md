# Set-identified model with a reduced-form map

Let $(\mathcal{Y}, \mathfrak{Y})$ and $(\Theta, \mathfrak{A})$ be standard Borel spaces of samples and of structural parameters, with $\Theta \subseteq \mathbb{R}^d$, $d < \infty$, and let $(\Phi, \mathfrak{B})$ and $(H, \mathfrak{D})$ be measurable spaces of reduced-form parameters and of parameters of interest, with $H \subseteq \mathbb{R}^k$, $k < \infty$. A *set-identified model* consists of the following data.

- A $\sigma$-finite measure $\nu$ on $\mathcal{Y}$ and, for every $\theta \in \Theta$, a measurable density $p(\cdot \mid \theta) : \mathcal{Y} \to [0, \infty]$ with $\int_{\mathcal{Y}} p(y \mid \theta)\, d\nu(y) = 1$, the density of the distribution of the sample $Y$ with respect to $\nu$.
- A measurable *reduced-form map* $g : \Theta \to \Phi$ such that $g(\theta) = g(\theta')$ if and only if $p(y \mid \theta) = p(y \mid \theta')$ for every $y \in \mathcal{Y}$. Its image $g(\Theta)$ is in $\mathfrak{B}$, and $g^{-1}(\{\phi\})$ is in $\mathfrak{A}$ for every $\phi \in \Phi$.
- For every $y \in \mathcal{Y}$ a $\mathfrak{B}$-measurable function $\hat p(y \mid \cdot) : \Phi \to [0, \infty]$, with $p(y \mid \theta) = \hat p(y \mid g(\theta))$ for all $y$ and $\theta$.
- A measurable map $h : \Theta \to H$, which gives the parameter of interest $\eta = h(\theta)$.

## Remarks

The conditions that $g(\Theta)$ is in $\mathfrak{B}$ and that the sets $g^{-1}(\{\phi\})$ are in $\mathfrak{A}$ are part of the formal statement. The model is also defined without them. Let $(\mathcal{Y}, \mathfrak{Y})$ and $(\Theta, \mathfrak{A})$ be standard Borel spaces of samples and of structural parameters, with $\Theta \subseteq \mathbb{R}^d$, $d < \infty$. For every $\theta \in \Theta$ the distribution of the sample $Y$ has a density $p(y \mid \theta)$ with respect to a fixed $\sigma$-finite measure on $\mathcal{Y}$. Let $g : (\Theta, \mathfrak{A}) \to (\Phi, \mathfrak{B})$ be a measurable *reduced-form map*: $g(\theta) = g(\theta')$ if and only if $p(y \mid \theta) = p(y \mid \theta')$ for every $y \in \mathcal{Y}$. Assume there is a $\mathfrak{B}$-measurable $\hat p(y \mid \cdot)$ with $p(y \mid \theta) = \hat p(y \mid g(\theta))$ for all $y$ and $\theta$. Let $h : (\Theta, \mathfrak{A}) \to (H, \mathfrak{D})$, with $H \subseteq \mathbb{R}^k$, $k < \infty$, give the parameter of interest $\eta = h(\theta)$.

In this wider model the identified sets, induced and conditional priors, and the posterior of $\phi$ are defined in the same way; the [multiple-prior class](multiple-prior-class.md) is defined with the two conditions.

See [Identified sets and point identification](identified-sets-and-point-identification.md).

See [Multiple-prior class of a reduced-form prior](multiple-prior-class.md).

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.1 with Definition 1 and footnote 3.
