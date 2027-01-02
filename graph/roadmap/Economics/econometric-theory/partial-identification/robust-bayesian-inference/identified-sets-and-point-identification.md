# Identified sets and point identification

In a [set-identified model](set-identified-model.md) with reduced-form map $g : \Theta \to \Phi$ and parameter of interest $\eta = h(\theta) \in H$, the *identified set* of $\theta$ at $\phi \in \Phi$ is $IS_\theta(\phi) = \{\theta \in \Theta : g(\theta) = \phi\}$, and the *identified set* of $\eta$ at $\phi$ is $IS_\eta(\phi) = \{h(\theta) : \theta \in IS_\theta(\phi)\}$. For $B \in \mathfrak{B}$ write $IS_\theta(B) = g^{-1}(B)$.

The parameter $\eta$ is called *point-identified* at $\phi$ if $IS_\eta(\phi)$ is a singleton. Otherwise it is called *set-identified* at $\phi$; this includes the case that $IS_\eta(\phi)$ is empty.

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.1 with Definition 1 and footnote 3.
