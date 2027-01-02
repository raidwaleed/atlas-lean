# Posterior class of the parameter of interest

In a [set-identified model](set-identified-model.md) with parameter of interest $\eta = h(\theta) \in H$ and with $p(y \mid \theta) = \hat p(y \mid g(\theta))$, let $\pi_\phi$ be a prior on $(\Phi, \mathfrak{B})$ with [multiple-prior class](multiple-prior-class.md) $\Pi_{\theta \mid \phi}$, and let $Y \in \mathcal{Y}$ be a sample with $0 < \int_\Phi \hat p(Y \mid \phi)\, d\pi_\phi(\phi) < \infty$. The posterior $\pi_{\phi \mid Y}$ of $\phi$ is the measure with density

$$
\hat p(Y \mid \phi) \Big/ \int_\Phi \hat p(Y \mid \phi')\, d\pi_\phi(\phi')
$$

with respect to $\pi_\phi$. The *posterior class* of $\eta$ is the set of measures on $(H, \mathfrak{D})$

$$
\Pi_{\eta \mid Y} = \Bigl\{ D \mapsto \int_\Phi \pi_{\theta \mid \phi}\bigl(\{\theta \in \Theta : h(\theta) \in D\}\bigr)\, d\pi_{\phi \mid Y}(\phi) \ :\ \pi_{\theta \mid \phi} \in \Pi_{\theta \mid \phi} \Bigr\} .
$$

## Remarks

The source's claims beyond the statement above. Every member of $\Pi_{\eta \mid Y}$ is a probability measure on $H$, and the posterior $\pi_{\phi \mid Y}$ is a probability measure on $\Phi$.

See [Conjugacy of posterior lower and upper probabilities](conjugacy-of-posterior-lower-and-upper-probabilities.md).

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.2 with equations (2.1)–(2.2), and Section 2.3 with equation (2.4).
