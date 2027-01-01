# Distance of the ω-limit set of the Beslon–Mazet–Soula network to the threshold

Consider a Beslon–Mazet–Soula network with $N$ neurons, weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$, and let $F:\mathbb R^N\to\mathbb R^N$ be its [update map](beslon-mazet-soula-update-map.md). Write $F^t$ for the $t$-th iterate of $F$.

The phase space is the box $\mathcal M=[V_{\min},V_{\max}]^N$ with

$$V_{\min}=\min\Bigl(0,\ \frac{1}{1-\gamma}\min_i\Bigl(\sum_{j}\min(W_{ij},0)+I^{\mathrm{ext}}_i\Bigr)\Bigr),$$

$$V_{\max}=\max\Bigl(0,\ \frac{1}{1-\gamma}\max_i\Bigl(\sum_{j}\max(W_{ij},0)+I^{\mathrm{ext}}_i\Bigr)\Bigr).$$

The ω-limit set $\Omega$ is the set of points $y\in\mathbb R^N$ such that, for some $x\in\mathcal M$, every neighbourhood of $y$ contains $F^t(x)$ for arbitrarily large times $t$.

The **distance of $\Omega$ to the threshold set** $\mathcal S=\{V\in\mathbb R^N:\ V_i=\theta\text{ for some }i\}$ is

$$d(\Omega,\mathcal S)=\inf_{y\in\Omega}\ \inf_{t\ge0}\ \min_{i}\ |F^t(y)_i-\theta|.$$

Here $N$ is any natural number, and $W_{ij}$, $\theta$, $\gamma$ and $I^{\mathrm{ext}}_i$ are any real numbers. For $\gamma=1$ the quotient $1/(1-\gamma)$ is read as $0$, and a minimum, maximum or infimum over an empty set is read as $0$.

For $N\ge1$ and $0\le\gamma<1$, see [Asymptotic trichotomy for the Beslon–Mazet–Soula network](asymptotic-trichotomy-for-the-beslon-mazet-soula-network.md) for the cases of zero and positive distance. For $0\le\gamma<1$, see [Invariance of the phase space of the Beslon–Mazet–Soula network](invariance-of-the-beslon-mazet-soula-phase-space.md).

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 2.1, Equations (10) and (11), Section 3.1, Definition 1, and Section 3.2, Equations (28) and (29), <https://doi.org/10.48550/arXiv.0706.0077>.
