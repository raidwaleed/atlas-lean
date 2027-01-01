# A one-neuron Beslon–Mazet–Soula ghost orbit that starts in the ω-limit set

Consider a Beslon–Mazet–Soula network with one neuron, whose synaptic weight on itself is $0$, with threshold $\theta>0$, leak rate $0\lt\gamma\lt1$ and external current $\theta(1-\gamma)$. Let $F$ be its [update map](beslon-mazet-soula-update-map.md): $F(V)=\gamma V+\theta(1-\gamma)$ for $V\lt\theta$, and $F(V)=\theta(1-\gamma)$ for $V\ge\theta$. Let $\Omega$ be its ω-limit set and $d(\Omega,\mathcal S)$ the [distance of $\Omega$ to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). Then:

1. The orbit of $0$ is a [ghost orbit](ghost-orbit-of-a-beslon-mazet-soula-network.md).
2. The point $\theta$ belongs to $\Omega$, and its orbit is a ghost orbit.
3. $d(\Omega,\mathcal S)=0$.

See [Asymptotic trichotomy for the Beslon–Mazet–Soula network](asymptotic-trichotomy-for-the-beslon-mazet-soula-network.md) for the role of the case $d(\Omega,\mathcal S)=0$.

## Remarks

The neuron in this example fires at time $0$ along the orbit of $\theta$. With three neurons, $\Omega$ can also contain a point along whose orbit some neuron never fires, at time $0$ either, and has the upper limit $\theta$. Let $\theta>0$ and $0\lt\gamma\lt1$, let the external currents be $0$, $\theta(1-\gamma)$ and $0$, let the weight from neuron $3$ to neuron $1$ be $\theta(1-\gamma)$, let the weights from the neurons $2$ and $3$ to neuron $3$ be $\theta$, and let all other weights be $0$. The orbit of $(0,0,0)$ converges to $(0,\theta,0)$, so this point belongs to $\Omega$. Along its own orbit the potential of neuron $1$ is $0$ at the times $0$ and $1$ and $\theta(1-\gamma^{t-1})$ at the times $t\ge1$. This is not part of the formal statement.

## Proof sketch

The orbit of $0$ is $F^t(0)=\theta(1-\gamma^t)$. It stays below $\theta$ and converges to $\theta$, so it is a ghost orbit, and $\theta\in\Omega$. This gives $d(\Omega,\mathcal S)=0$. Since $F(\theta)=\theta(1-\gamma)=F(0)$, the orbits of $\theta$ and $0$ agree from time $1$ on.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 3.4, Example 1, <https://doi.org/10.48550/arXiv.0706.0077>.
