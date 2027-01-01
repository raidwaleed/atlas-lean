# Asymptotic trichotomy for the Beslon–Mazet–Soula network

Consider a Beslon–Mazet–Soula network with $N\ge1$ neurons, threshold $\theta\in\mathbb R$ and leak rate $0\le\gamma<1$, with any real weights and external currents. Let $F$ be its [update map](beslon-mazet-soula-update-map.md), and let $\mathcal M$ be its phase space, $\Omega$ its ω-limit set and $d(\Omega,\mathcal S)$ the [distance of $\Omega$ to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). Let

$$V^{+}=\max_i\ \sup_{x\in\mathcal M}\ \limsup_{t\to\infty}F^t(x)_i$$

be the largest asymptotic potential.

Then exactly one of the following holds:

1. $V^{+}\lt\theta$ (*neural death*);
2. $d(\Omega,\mathcal S)>0$ and $V^{+}>\theta$ (*stable periodic regime*);
3. $d(\Omega,\mathcal S)=0$ (*unstable periodic regime*, or edge of chaos).

Moreover, $d(\Omega,\mathcal S)=0$ implies $V^{+}\ge\theta$.

See [Stable periodic regime of the Beslon–Mazet–Soula network](stable-periodic-regime-of-the-beslon-mazet-soula-network.md) for the dynamics when $d(\Omega,\mathcal S)>0$, and [Neural death in the Beslon–Mazet–Soula network](neural-death-in-the-beslon-mazet-soula-network.md) for the dynamics when $V^{+}\lt\theta$. See [A one-neuron Beslon–Mazet–Soula ghost orbit that starts in the ω-limit set](ghost-orbit-in-the-omega-limit-set-of-a-one-neuron-network.md) for an example of the third case.

## Remarks

The source's claims beyond the statement above.

In the third case the system shows a weak form of sensitivity to initial conditions. This is not part of the formal statement.

## Proof sketch

Let $V^{+}\lt\theta$. Then $d(\Omega,\mathcal S)=\theta-V^{+}>0$ by [Neural death in the Beslon–Mazet–Soula network](neural-death-in-the-beslon-mazet-soula-network.md). This excludes the third case and proves the last claim.

Let $V^{+}=\theta$. For $x\in\mathcal M$ and a neuron $i$, the upper limit of $F^t(x)_i$ is the $i$-th entry of a point of $\Omega$, so its distance to $\theta$ is at least $d(\Omega,\mathcal S)$. If $d(\Omega,\mathcal S)$ were positive, all these upper limits would be at most $\theta-d(\Omega,\mathcal S)$, and so would $V^{+}$. Hence $d(\Omega,\mathcal S)=0$.

If $V^{+}>\theta$, the second or the third case holds, according to whether $d(\Omega,\mathcal S)$ is positive or zero.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 3.6, Equations (45) and (46) and Theorem 4, <https://doi.org/10.48550/arXiv.0706.0077>.
