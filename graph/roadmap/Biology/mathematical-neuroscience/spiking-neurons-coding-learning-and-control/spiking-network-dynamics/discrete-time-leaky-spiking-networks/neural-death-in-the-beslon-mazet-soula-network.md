# Neural death in the Beslon–Mazet–Soula network

Consider a Beslon–Mazet–Soula network with $N\ge1$ neurons, threshold $\theta\in\mathbb R$, leak rate $0\le\gamma<1$ and external currents $I^{\mathrm{ext}}_i$, with any real weights. Let $F$ be its [update map](beslon-mazet-soula-update-map.md), and let $\mathcal M$ be its phase space, $\Omega$ its ω-limit set and $d(\Omega,\mathcal S)$ the [distance of $\Omega$ to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). Let

$$V^{+}=\max_i\ \sup_{x\in\mathcal M}\ \limsup_{t\to\infty}F^t(x)_i$$

be the largest asymptotic potential, and let $V^\ast\in\mathbb R^N$ be the vector with the entries $V^\ast_i=I^{\mathrm{ext}}_i/(1-\gamma)$.

If $V^{+}\lt\theta$, then:

1. $V^{+}=\max_iV^\ast_i$.
2. $d(\Omega,\mathcal S)=\theta-V^{+}$.
3. $\Omega=\{V^\ast\}$.
4. $V^\ast$ is a fixed point of $F$ at which no neuron fires: $F(V^\ast)=V^\ast$, and $V^\ast_i\lt\theta$ for every $i$.

See [Asymptotic trichotomy for the Beslon–Mazet–Soula network](asymptotic-trichotomy-for-the-beslon-mazet-soula-network.md) for the other values of $V^{+}$.

## Proof sketch

Let $x\in\mathcal M$. Since $V^{+}\lt\theta$, every entry of $F^t(x)$ is below $\theta$ from some time on. From then on $F$ acts on each entry by $V_i\mapsto\gamma V_i+I^{\mathrm{ext}}_i$, and the orbit converges to $V^\ast$. So $\Omega=\{V^\ast\}$, and the upper limit of $F^t(x)_i$ is $V^\ast_i$, which gives $V^{+}=\max_iV^\ast_i$. Hence every $V^\ast_i$ is below $\theta$, and $V^\ast$ is a fixed point of $F$. The distance of $\Omega$ to the threshold is $\min_i(\theta-V^\ast_i)=\theta-V^{+}$.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 3.6, Theorem 4, item 1, <https://doi.org/10.48550/arXiv.0706.0077>.
