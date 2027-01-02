# Information partial directed coherence

Let $A$ and $W$ be complex matrices whose rows and columns are indexed by a finite set of channels. For channels $i$ and $j$, the *information partial directed coherence* (information PDC) from $j$ to $i$ is

$$\iota\pi_{ij}=\frac{A_{ij}}{\sqrt{\operatorname{Re}W_{ii}}\,\sqrt{\operatorname{Re}\,(A^{H}W^{-1}A)_{jj}}},$$

where $A^{H}$ is the conjugate transpose of $A$. The square root of a negative number is taken to be $0$, a quotient with denominator $0$ has the value $0$, and $W^{-1}$ is the zero matrix when $W$ is not invertible.

If $W$ is Hermitian and positive definite and $\mathbf a_j$ is column $j$ of $A$, then $W_{ii}\gt 0$ and $(A^{H}W^{-1}A)_{jj}=\mathbf a_j^{H}W^{-1}\mathbf a_j\ge 0$, so both real parts can be left out. In particular, for $W=I$ one has $\iota\pi_{ij}=A_{ij}/\sqrt{\sum_k|A_{kj}|^2}$.

See [Information directed transfer function](information-directed-transfer-function.md) for the companion measure, and [Information PDC and information DTF as coherences](information-pdc-and-information-dtf-as-coherences.md) for its relation to coherence when $W$ is positive definite and $A$ is invertible. See [Information PDC and information DTF as coherences of stationary processes](information-pdc-and-information-dtf-of-stationary-processes.md) for multichannel signals.

## Remarks

The source's claims beyond the statement above. For a zero-mean wide-sense stationary signal $\mathbf x(n)=\sum_{l\ge1}\mathbf A(l)\mathbf x(n-l)+\mathbf w(n)$ with several channels, for example local field potentials or EEG from several brain areas, the source takes $A=\bar A(\omega)=I-\sum_{l\ge1}\mathbf A(l)e^{-\mathrm j\omega l}$ at the frequencies $\omega$ at which this series converges, and for $W$ the positive definite covariance matrix $\boldsymbol\Sigma_{\mathbf w}$ of the innovations $\mathbf w(n)$. For $\boldsymbol\Sigma_{\mathbf w}=I$ the measure agrees with the classical partial directed coherence at every frequency at which the column of the source channel is not zero.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Section 2 (autoregressive model, definition of $\iota$PDC), <https://doi.org/10.48550/arXiv.1012.0353>.
