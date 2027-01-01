# Beslon–Mazet–Soula update map

A Beslon–Mazet–Soula network with $N$ neurons, $N$ a natural number, is given by real numbers: the synaptic weight $W_{ij}$ from neuron $j$ to neuron $i$, for all $i$ and $j$, a firing threshold $\theta$, a leak rate $\gamma$, and a constant external current $I^{\mathrm{ext}}_i$ of each neuron $i$. Its **update map** $F:\mathbb R^N\to\mathbb R^N$ sends a vector $V$ of membrane potentials to the vector with entries

$$F_i(V)=\gamma V_i\bigl(1-Z(V_i)\bigr)+\sum_{j=1}^{N}W_{ij}Z(V_j)+I^{\mathrm{ext}}_i,\qquad i=1,\dots,N,$$

where $Z(x)=1$ if $x\ge\theta$ and $Z(x)=0$ if $x\lt\theta$.

See [Distance of the ω-limit set of the Beslon–Mazet–Soula network to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md) for the ω-limit set of its iterates, and [Beslon–Mazet–Soula update map on vectors with the same firing pattern](beslon-mazet-soula-update-map-on-a-constant-firing-pattern.md) for the difference of two of its values.

## Remarks

The source's claims beyond the statement above. The source takes $N>0$, $\theta>0$ and $0\le\gamma<1$. The potentials evolve in discrete time by $V(t+1)=F(V(t))$, for all neurons at once. Neuron $i$ fires at time $t$ when $V_i(t)\ge\theta$. It is then reset, which removes its leak term, and each neuron $k$ receives the input $W_{ki}$. Let $\mathcal S=\{V:\ V_i=\theta\text{ for some }i\}$. Every point outside $\mathcal S$ has a neighbourhood on which the firing pattern is constant, so $F$ can fail to be locally affine only at points of $\mathcal S$. In this sense $\mathcal S$ is the only source of complexity.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 1.1, Equations (1) and (2), <https://doi.org/10.48550/arXiv.0706.0077>.
