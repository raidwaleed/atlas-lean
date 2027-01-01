# Zero mode and energies of structural eigenmodes

Let $A$ be a symmetric real matrix with non-negative entries, indexed by a finite nonempty set of nodes, whose row sums $d_v = \sum_u A_{vu}$ are all positive. Let $K = \mathrm{diag}(d_v)$ and let

$$Q_A = K^{-1/2}\,(K - A)\,K^{-1/2}$$

be the symmetrically normalised Laplacian. Let $Z$ be a real matrix with rows and columns indexed by the nodes and with $Z^\top Z = I$, and let $\mu_i$ be real numbers such that $Q_A = Z\, \mathrm{diag}(\mu_i)\, Z^\top$. The columns of $Z$ are called structural eigenmodes.

**Theorem.** The vector $z_0$ with the entries

$$(z_0)_v = \frac{\sqrt{d_v}}{\sqrt{\sum_u d_u}}$$

has Euclidean norm $1$ and satisfies $Q_A z_0 = 0$. For every $i$,

$$\mu_i = \frac12 \sum_{u, v} A_{uv} \left( \frac{Z_{ui}}{\sqrt{d_u}} - \frac{Z_{vi}}{\sqrt{d_v}} \right)^2 \qquad \text{and} \qquad 0 \le \mu_i \le 2,$$

where the sum runs over all ordered pairs of nodes.

See [Laplacian eigenmode approximation of a functional network](laplacian-eigenmode-approximation-of-a-functional-network.md) for the use of these modes, and [Connected-component multiplicity and bipartiteness of the normalized connectome Laplacian](../../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/connectome-laplacian-eigenmodes/connectome-normalized-laplacian-multiplicity-and-bipartiteness.md) for the multiplicity of the eigenvalue $0$ and for the eigenvalue $2$ when the diagonal of $A$ is zero and there are at least two nodes.

## Remarks

The source's claims beyond the statement above. Eigenmodes with a larger eigenvalue differ more across the end nodes of edges, in the sense of the formula for $\mu_i$: the sum of the squared differences of the values $Z_{vi}/\sqrt{d_v}$ over the edges, with the weights $A_{uv}$, is larger. The source speaks of a higher spatial frequency.

## Proof sketch

Since $(K - A)\mathbf{1} = 0$, one has $Q_A K^{1/2} \mathbf{1} = K^{-1/2} (K - A) \mathbf{1} = 0$, and $z_0$ is $K^{1/2} \mathbf{1}$ divided by its norm. With $z_i$ the column $i$ of $Z$ and $y_v = Z_{vi}/\sqrt{d_v}$, one has $\mu_i = z_i^\top Q_A z_i = \frac12 \sum_{u, v} A_{uv} (y_u - y_v)^2$. The upper bound follows from $(y_u - y_v)^2 \le 2 y_u^2 + 2 y_v^2$ and $\sum_v d_v y_v^2 = 1$.

## Sources

- P. Tewarie, B. Prasse, J. Meier, et al., "Predicting time-resolved electrophysiological brain networks from structural eigenmodes", Human Brain Mapping 43 (2022) 4475–4491, Section 2.5, Equations (3)–(6), <https://doi.org/10.1002/hbm.25967> (PMC9435022).
