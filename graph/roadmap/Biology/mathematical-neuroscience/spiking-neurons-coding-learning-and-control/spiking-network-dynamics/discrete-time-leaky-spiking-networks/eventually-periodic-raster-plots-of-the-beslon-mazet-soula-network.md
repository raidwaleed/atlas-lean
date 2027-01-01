# Eventually periodic raster plots of the Beslon–Mazet–Soula network at positive distance to the threshold

Consider a Beslon–Mazet–Soula network with $N$ neurons, threshold $\theta\in\mathbb R$ and leak rate $0\le\gamma<1$, with any real weights and external currents. Let $F$ be its [update map](beslon-mazet-soula-update-map.md), and let $\mathcal M$ be its phase space, $\Omega$ its ω-limit set and $d=d(\Omega,\mathcal S)$ the [distance of $\Omega$ to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). Write $\|V\|_\infty=\max_i|V_i|$. The raster plot of $V\in\mathbb R^N$ is the sequence $(\eta_t(V))_{t\ge0}$ in $\{0,1\}^N$ with $\eta_{t,i}(V)=1$ if $F^t(V)_i\ge\theta$ and $\eta_{t,i}(V)=0$ otherwise.

If $d>0$, then for every $x\in\mathcal M$ there are a point $y\in\Omega$ and a time $T\ge0$ such that

$$\|F^{T+s}(x)-F^s(y)\|_\infty\le\gamma^s\,d\quad\text{and}\quad\eta_{T+s}(x)=\eta_s(y)\qquad\text{for all } s\ge0,$$

and there is $n\ge1$ with $\eta_{t+n}(x)=\eta_t(x)$ for all $t\ge T$.

See [Stable periodic regime of the Beslon–Mazet–Soula network](stable-periodic-regime-of-the-beslon-mazet-soula-network.md) for the points of $\Omega$ when $d>0$. For $N\ge1$ and $\theta>0$, see [Stable periodic limit sets and eventually periodic raster plots of the Beslon–Mazet–Soula network for generic parameters](eventually-periodic-dynamics-of-the-beslon-mazet-soula-network-for-generic-parameters.md).

## Proof sketch

The map $F$ sends the compact box $\mathcal M$ into itself, so the orbit of $x$ accumulates at some point $y\in\Omega$, and $\|F^T(x)-y\|_\infty\lt d$ for some $T$. Every entry of $F^s(y)$ is at distance at least $d$ from $\theta$. So $F^T(x)$ and $y$ have the same firing pattern, and one step of $F$ multiplies the difference of their entries by $\gamma$ or by $0$. By induction the same holds at all later times. Since $d>0$, the point $y$ is periodic, and so is its raster plot, with which the raster plot of $x$ agrees from time $T$ on.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 5.4, Theorem 6, <https://doi.org/10.48550/arXiv.0706.0077>.
