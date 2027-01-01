# Laplacian eigenmode approximation of a functional network

Let $W$ and $Z$ be real matrices whose rows and columns are indexed by a finite set of nodes, and let $z_i$ be the columns of $Z$. Let $s_v = \sum_u W_{vu}$ be the row sums of $W$, let $K = \mathrm{diag}(s_v)$, and put

$$Q_W = K^{-1/2}\,(K - W)\,K^{-1/2}, \qquad p_i = z_i^\top Q_W z_i.$$

The **eigenmode approximation** of $W$ in the modes $z_i$ is the matrix

$$W_{\mathrm{apx}} = K - K^{1/2}\, Z\, \mathrm{diag}(p_i)\, Z^\top K^{1/2}.$$

Here $K^{1/2}$ and $K^{-1/2}$ are the diagonal matrices with the entries $\sqrt{s_v}$ and $1/\sqrt{s_v}$, where the square root of a negative number and the quotient $1/0$ are taken to be $0$.

See [Normalized](../../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/normalized.md) for the matrix $Q_W$, [Zero mode and energies of structural eigenmodes](zero-mode-and-energies-of-structural-eigenmodes.md) for the modes of a structural network, and [Least-squares weights and exactness of the eigenmode approximation](least-squares-weights-and-exactness-of-the-eigenmode-approximation.md) for the weights $p_i$ when $W$ is symmetric with non-negative entries and positive row sums and the columns of $Z$ are orthonormal eigenvectors of the normalised Laplacian of a structural network.

## Remarks

The source's claims beyond the statement above. In the source, $W = W(t)$ is a symmetric non-negative functional connectivity matrix at time $t$ with positive row sums, for example a matrix of instantaneous amplitude correlations that are all non-negative, or of phase-locking values. The matrix $Z$ is orthogonal, and its columns are eigenvectors of the symmetrically normalised Laplacian of a structural connectivity matrix. The approximation rests on the assumption $Q_W(t) \approx Z P(t) Z^\top$ with $P(t)$ diagonal, i.e. that the functional Laplacian nearly shares the structural eigenbasis. For any diagonal matrix $P(t)$ of weights the source takes the network $K - K^{1/2}\, Z P(t) Z^\top K^{1/2}$; the definition above has the least-squares weights $P(t) = \mathrm{diag}(p_i)$.

## Sources

- P. Tewarie, B. Prasse, J. Meier, et al., "Predicting time-resolved electrophysiological brain networks from structural eigenmodes", Human Brain Mapping 43 (2022) 4475–4491, Section 2.5, Equations (3)–(6), <https://doi.org/10.1002/hbm.25967> (PMC9435022).
