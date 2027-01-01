# Least-squares weights and exactness of the eigenmode approximation

Let $A$ and $W$ be real matrices indexed by the same finite set of nodes. Let $W$ be symmetric with non-negative entries and positive row sums $s_v = \sum_u W_{vu}$. For a matrix $M$ let $K_M$ be the diagonal matrix of its row sums and

$$Q_M = K_M^{-1/2}\,(K_M - M)\,K_M^{-1/2},$$

where the diagonal entry of $K_M^{-1/2}$ is taken to be $0$ for a row sum that is not positive. Let $Z$ be a real matrix with rows and columns indexed by the nodes, with $Z^\top Z = I$ and with columns $z_i$, and let $\mu_i$ be real numbers such that $Q_A = Z\, \mathrm{diag}(\mu_i)\, Z^\top$. Let $p_i = z_i^\top Q_W z_i$ be the Rayleigh quotient of $Q_W$ at $z_i$.

**Theorem.**

1. The vector $p = (p_i)$ is the unique minimiser of $\lVert Q_W - Z\, \mathrm{diag}(q_i)\, Z^\top \rVert_F$ over all real vectors $q = (q_i)$, where $\lVert \cdot \rVert_F$ is the Frobenius norm.
2. For every $i$, with the sum over all ordered pairs of nodes,

    $$p_i = \frac12 \sum_{u, v} W_{uv} \left( \frac{Z_{ui}}{\sqrt{s_u}} - \frac{Z_{vi}}{\sqrt{s_v}} \right)^2 \qquad \text{and} \qquad 0 \le p_i \le 2.$$

3. The [eigenmode approximation](laplacian-eigenmode-approximation-of-a-functional-network.md) of $W$ in the modes $z_i$ is equal to $W$ if and only if $Z^\top Q_W Z$ is a diagonal matrix.
4. If the numbers $\mu_i$ are pairwise distinct, then the eigenmode approximation of $W$ in the modes $z_i$ is equal to $W$ if and only if $Q_A Q_W = Q_W Q_A$.

See [Zero mode and energies of structural eigenmodes](zero-mode-and-energies-of-structural-eigenmodes.md) for the numbers $\mu_i$ when $A$ is symmetric with non-negative entries and positive row sums and there is at least one node.

## Remarks

The source's claims beyond the statement above. The residual $\lVert Q_W - Z\,\mathrm{diag}(p_i)\,Z^\top\rVert_F$ is the distance of $Q_W$ from the matrices that are diagonal in the basis $Z$. If the $\mu_i$ are pairwise distinct, these are the functions of $Q_A$, so the residual measures how far the functional network departs from a function of the structural Laplacian. For a time-dependent network $W = W(t)$ the weights form a diagonal matrix $P(t)$. The source restricts $P(t)$ to a subset of the eigenmodes to identify which structural spatial frequencies carry the time-varying functional interactions. It reports that in resting-state MEG recordings amplitude connectivity is captured by structural eigenmodes better than phase connectivity, and both far better than by direct structural links.

## Proof sketch

By the orthogonal invariance of the Frobenius norm, $\lVert Q_W - Z\, \mathrm{diag}(q_i)\, Z^\top \rVert_F = \lVert Z^\top Q_W Z - \mathrm{diag}(q_i) \rVert_F$. Among the diagonal matrices the one closest to $Z^\top Q_W Z$ is its diagonal, whose entries are $z_i^\top Q_W z_i$. For item 2 put $y_v = Z_{vi}/\sqrt{s_v}$. Then $p_i = \frac12 \sum_{u, v} W_{uv} (y_u - y_v)^2$, and the upper bound follows from $(y_u - y_v)^2 \le 2 y_u^2 + 2 y_v^2$ and $\sum_v s_v y_v^2 = 1$. As $K_W^{1/2}$ is invertible, the approximation is equal to $W$ if and only if $Q_W = Z\, \mathrm{diag}(p_i)\, Z^\top$. For item 4, $Q_W$ commutes with $Q_A$ if and only if $Z^\top Q_W Z$ commutes with $\mathrm{diag}(\mu_i)$. When the $\mu_i$ are pairwise distinct, this holds if and only if $Z^\top Q_W Z$ is diagonal.

## Sources

- P. Tewarie, B. Prasse, J. Meier, et al., "Predicting time-resolved electrophysiological brain networks from structural eigenmodes", Human Brain Mapping 43 (2022) 4475–4491, Section 2.5, Equations (3)–(6), <https://doi.org/10.1002/hbm.25967> (PMC9435022).
