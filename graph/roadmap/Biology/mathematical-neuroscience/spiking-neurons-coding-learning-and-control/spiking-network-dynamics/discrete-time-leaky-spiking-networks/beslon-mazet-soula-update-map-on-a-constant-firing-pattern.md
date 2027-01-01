# Beslon–Mazet–Soula update map on vectors with the same firing pattern

Consider a Beslon–Mazet–Soula network with $N$ neurons, threshold $\theta\in\mathbb R$ and leak rate $\gamma\in\mathbb R$, with any real weights and external currents, and let $F$ be its [update map](beslon-mazet-soula-update-map.md). Let $U,V\in\mathbb R^N$ have the same firing pattern: for every $j$, $V_j\ge\theta$ if and only if $U_j\ge\theta$. Then for every $i$

$$F_i(V)-F_i(U)=\begin{cases}0&\text{if }V_i\ge\theta,\\ \gamma\,(V_i-U_i)&\text{if }V_i\lt\theta.\end{cases}$$

So on the set of all vectors with a given firing pattern $\eta\in\{0,1\}^N$, where $\eta_i=1$ means $V_i\ge\theta$, the map $F$ is affine, and its linear part is diagonal with the entries $\gamma(1-\eta_i)$. If $0\le\gamma<1$, it is a contraction there: $|F_i(V)-F_i(U)|\le\gamma\,|V_i-U_i|$ for every $i$.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 2.3, Proposition 1, <https://doi.org/10.48550/arXiv.0706.0077>.
