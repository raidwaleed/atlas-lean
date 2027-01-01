# Stable periodic regime of the Beslon–Mazet–Soula network

Consider a Beslon–Mazet–Soula network with $N$ neurons, threshold $\theta\in\mathbb R$ and leak rate $0\le\gamma<1$, with any real weights and external currents. Let $F$ be its [update map](beslon-mazet-soula-update-map.md), and let $\Omega$ be its ω-limit set and $d=d(\Omega,\mathcal S)$ the [distance of $\Omega$ to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). Write $\|V\|_\infty=\max_i|V_i|$. The raster plot of $V\in\mathbb R^N$ is the sequence $(\eta_t)_{t\ge0}$ in $\{0,1\}^N$ with $\eta_{t,i}=1$ if $F^t(V)_i\ge\theta$ and $\eta_{t,i}=0$ otherwise.

If $d>0$, then:

1. $\Omega$ is finite, and $F(\Omega)\subseteq\Omega$.
2. Every $y\in\Omega$ is periodic: $F^n(y)=y$ for some $n\ge1$.
3. For every $y\in\Omega$ and every $V\in\mathbb R^N$ with $\|V-y\|_\infty\lt d$,

    $$\|F^t(V)-F^t(y)\|_\infty\le\gamma^t\,\|V-y\|_\infty\qquad\text{for all } t\ge0.$$

4. Distinct points of $\Omega$ have distinct raster plots.

For $N\ge1$ and $\theta>0$, see [Distance to the threshold of the Beslon–Mazet–Soula network for generic parameters](generic-periodicity-of-the-beslon-mazet-soula-spiking-network.md) for the size of the set of parameters with $d=0$. See [Eventually periodic raster plots of the Beslon–Mazet–Soula network at positive distance to the threshold](eventually-periodic-raster-plots-of-the-beslon-mazet-soula-network.md) for the orbits that start in the phase space.

## Proof sketch

If two vectors have the same firing pattern, one step of $F$ multiplies the difference of their $i$-th entries by $\gamma$, or by $0$ if neuron $i$ fires. Let $y\in\Omega$ and $\|V-y\|_\infty\lt d$. Every entry of $F^t(y)$ is at distance at least $d$ from $\theta$, so $V$ and $y$ have the same firing pattern, and by induction $F^t(V)$ and $F^t(y)$ have the same firing pattern for all $t$. This gives the third claim.

A point of $\Omega$ is approached again and again by one orbit, and with the third claim it returns arbitrarily close to itself. The contraction then makes it periodic. Two points of $\Omega$ at distance less than $d$, or with the same raster plot, approach each other at rate $\gamma^t$; since both are periodic, they are equal. So the points of $\Omega$ are at distance at least $d$ from each other, and they lie in a compact box, hence $\Omega$ is finite.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 3.3, Theorem 1, <https://doi.org/10.48550/arXiv.0706.0077>.
