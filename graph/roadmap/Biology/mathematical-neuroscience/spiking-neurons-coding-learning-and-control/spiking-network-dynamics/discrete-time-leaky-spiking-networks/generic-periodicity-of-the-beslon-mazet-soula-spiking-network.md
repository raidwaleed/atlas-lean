# Distance to the threshold of the Beslon–Mazet–Soula network for generic parameters

Fix a number $N\ge1$ of neurons, a threshold $\theta>0$ and a leak rate $0\le\gamma<1$. For synaptic weights $W=(W_{ij})\in\mathbb R^{N\times N}$ and external currents $I^{\mathrm{ext}}\in\mathbb R^N$, let $F$ be the [update map](beslon-mazet-soula-update-map.md) of the Beslon–Mazet–Soula network with these parameters, and let $d(\Omega,\mathcal S)$ be the [distance of its ω-limit set to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md): the infimum of $|F^t(y)_i-\theta|$ over the points $y$ of the ω-limit set $\Omega$, the times $t\ge0$ and the neurons $i$.

Then the set of parameters

$$\{(W,I^{\mathrm{ext}})\in\mathbb R^{N\times N}\times\mathbb R^N:\ d(\Omega,\mathcal S)=0\}$$

is meagre, that is, contained in a countable union of nowhere dense sets, and has Lebesgue measure zero.

See [Stable periodic regime of the Beslon–Mazet–Soula network](stable-periodic-regime-of-the-beslon-mazet-soula-network.md) and [Eventually periodic raster plots of the Beslon–Mazet–Soula network at positive distance to the threshold](eventually-periodic-raster-plots-of-the-beslon-mazet-soula-network.md) for the dynamics when $d(\Omega,\mathcal S)>0$, and [Stable periodic limit sets and eventually periodic raster plots of the Beslon–Mazet–Soula network for generic parameters](eventually-periodic-dynamics-of-the-beslon-mazet-soula-network-for-generic-parameters.md) for the consequences.

## Remarks

The source's claims beyond the statement above. For independent Gaussian weights with mean $0$ and variance $C^2/N$ and no external current, the source reports numerical results in which $d(\Omega,\mathcal S)$ comes close to $0$ across a line in the $(C,\gamma)$ plane, more sharply for larger $N$. It interprets the regime that had been called chaotic for this model as a regime of periodic orbits with exponentially long periods, which over finite numerical observation times can look like chaos.

## Proof sketch

Fix an initial vector, a time $t\ge1$ and the firing patterns at the times $0,\dots,t-1$. For the parameters whose orbit has these patterns, the $i$-th entry of $F^t(V)$, where $V$ is the initial vector, is given by one affine function of $(W,I^{\mathrm{ext}})$, in which the coefficient of $I^{\mathrm{ext}}_i$ is at least $1$. So the parameters for which this entry equals $\theta$ lie on a hyperplane of the parameter space, which is nowhere dense and has measure zero.

This step treats one initial vector and one pattern sequence. A proof has to control all of them together, and also the case in which the numbers $|F^t(y)_i-\theta|$ become arbitrarily small without being zero.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), section on two theorems about the structure of the ω-limit set, Theorem 3, for parameters in a compact set, and section "Discussion" (random synapses), <https://doi.org/10.48550/arXiv.0706.0077>.
