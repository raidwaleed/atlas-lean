# Ghost orbit of a Beslon–Mazet–Soula network

Consider a Beslon–Mazet–Soula network with $N$ neurons, threshold $\theta\in\mathbb R$ and leak rate $\gamma\in\mathbb R$, with any real weights and external currents, and let $F$ be its [update map](beslon-mazet-soula-update-map.md). The orbit of a vector $V\in\mathbb R^N$ is called a **ghost orbit** when there is a neuron $i$ such that

$$F^t(V)_i\lt\theta\ \text{ for every }t>0,\qquad\limsup_{t\to\infty}F^t(V)_i=\theta.$$

An upper limit $-\infty$ is read as $0$ here.

So the neuron $i$ does not fire after time $0$, although its potential comes arbitrarily close to the threshold or, if $\theta=0$, tends to $-\infty$. In particular, an orbit along which some neuron never fires, at time $0$ either, and has the upper limit $\theta$ is a ghost orbit.

See [A one-neuron Beslon–Mazet–Soula ghost orbit that starts in the ω-limit set](ghost-orbit-in-the-omega-limit-set-of-a-one-neuron-network.md) for an example.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 3.4, Definition 3, <https://doi.org/10.48550/arXiv.0706.0077>.
