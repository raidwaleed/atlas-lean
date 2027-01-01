# Conjugacy of posterior lower and upper probabilities

In a [set-identified model](set-identified-model.md) with parameter of interest $\eta \in H$, let $\Pi_{\eta \mid Y}$ be the [posterior class](posterior-class-of-the-parameter-of-interest.md) of $\eta$ for a prior $\pi_\phi$ and a sample $Y$. The *posterior lower and upper probabilities* of $D \in \mathfrak{D}$ are

$$
\pi_{\eta \mid Y *}(D) = \inf_{\pi_{\eta \mid Y} \in \Pi_{\eta \mid Y}} \pi_{\eta \mid Y}(D), \qquad \pi^*_{\eta \mid Y}(D) = \sup_{\pi_{\eta \mid Y} \in \Pi_{\eta \mid Y}} \pi_{\eta \mid Y}(D).
$$

Suppose that $\Pi_{\eta \mid Y}$ is nonempty and that each of its members is a probability measure on $H$. Then for every $D \in \mathfrak{D}$

$$
\pi_{\eta \mid Y *}(D) = 1 - \pi^*_{\eta \mid Y}(H \setminus D).
$$

## Remarks

Over an empty class the declaration takes the infimum $\infty$ and the supremum $0$.

If $(\Phi, \mathfrak{B})$ is a standard Borel space and $\pi_\phi(g(\Theta)) = 1$ for the reduced-form map $g$, then $\Pi_{\eta \mid Y}$ is nonempty and every member of it is a probability measure on $H$, so $\pi_{\eta \mid Y *}(D) = 1 - \pi^*_{\eta \mid Y}(H \setminus D)$ for every $D \in \mathfrak{D}$; the reason is that there is a measurable $s : \Phi \to \Theta$ with $g(s(\phi)) = \phi$ for $\pi_\phi$-almost every $\phi$.

See [Posterior lower and upper probabilities as containment and hitting probabilities](posterior-lower-and-upper-probabilities.md).

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.3 with equation (2.4).
