# Invariance of the phase space of the Beslon–Mazet–Soula network

Consider a Beslon–Mazet–Soula network with $N$ neurons, threshold $\theta\in\mathbb R$ and leak rate $0\le\gamma<1$, with any real weights and external currents. Let $F$ be its [update map](beslon-mazet-soula-update-map.md), and let $\mathcal M=[V_{\min},V_{\max}]^N$ be its phase space, with the numbers $V_{\min}$ and $V_{\max}$ given in [Distance of the ω-limit set of the Beslon–Mazet–Soula network to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md).

Then $F$ maps $\mathcal M$ into itself: $F(V)\in\mathcal M$ for every $V\in\mathcal M$.

## Remarks

Every orbit of $F$ approaches $\mathcal M$: the distance of $F^t(V)$ to $\mathcal M$ tends to $0$ as $t\to\infty$, for every $V\in\mathbb R^N$. An orbit that starts outside $\mathcal M$ need not enter it. This is not part of the formal statement.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 2.1, <https://doi.org/10.48550/arXiv.0706.0077>.
