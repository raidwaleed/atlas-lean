# Information directed transfer function

Let $H$ and $W$ be complex matrices whose rows and columns are indexed by a finite set of channels. For channels $i$ and $j$, the *information directed transfer function* (information DTF) from $j$ to $i$ is

$$\iota\gamma_{ij}=\frac{H_{ij}\,\sqrt{1/\operatorname{Re}\,(W^{-1})_{jj}}}{\sqrt{\operatorname{Re}\,(HWH^{H})_{ii}}},$$

where $H^{H}$ is the conjugate transpose of $H$. The square root of a negative number is taken to be $0$, a quotient with denominator $0$ has the value $0$, and $W^{-1}$ is the zero matrix when $W$ is not invertible.

If $W$ is Hermitian and positive definite, then $(W^{-1})_{jj}\gt 0$ and $(HWH^{H})_{ii}\ge 0$, so both real parts can be left out. In particular, for $W=I$ one has $\iota\gamma_{ij}=H_{ij}/\sqrt{\sum_k|H_{ik}|^2}$.

See [Information partial directed coherence](information-partial-directed-coherence.md) for the companion measure, and [Information PDC and information DTF as coherences](information-pdc-and-information-dtf-as-coherences.md) for its relation to coherence when $W$ is positive definite and $H$ is invertible. See [Information PDC and information DTF as coherences of stationary processes](information-pdc-and-information-dtf-of-stationary-processes.md) for multichannel signals.

## Remarks

The source's claims beyond the statement above. For a zero-mean wide-sense stationary signal $\mathbf x(n)=\sum_{l\ge0}\mathbf H(l)\mathbf w(n-l)$ with several channels, the source takes $H=\bar H(\omega)=\sum_{l\ge0}\mathbf H(l)e^{-\mathrm j\omega l}$ at the frequencies $\omega$ at which this series converges, and for $W$ the positive definite covariance matrix $\boldsymbol\Sigma_{\mathbf w}$ of the innovations $\mathbf w(n)$, which are uncorrelated at different times. For almost every such $\omega$, $(HWH^{H})_{ii}$ is the value at $\omega$ of the spectrum of the target channel $x_i$. The number $1/(W^{-1})_{jj}$ is the variance $\rho_{jj}$ of the residual of $w_j(n)$ after linear prediction from the $w_l(n)$ with $l\neq j$. For $\boldsymbol\Sigma_{\mathbf w}=I$ the measure agrees with the classical directed transfer function at every frequency at which the row of the target channel is not zero.

The source's definition (13) prints the spectrum of the channel $x_j$ in place of that of $x_i$, which can give a modulus above $1$: for $H=\begin{pmatrix}1&2\\0&1\end{pmatrix}$, $W=I$, $i=1$ and $j=2$ the quotient would be $2$, while $\iota\gamma_{12}=2/\sqrt5$. The proof in the source uses the spectrum of $x_i$.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Section 2 (moving-average model, definition of $\iota$DTF; the printed formula (13) has the vector of channel $j$ in place of that of channel $i$ in the denominator), Theorem 2 (with the normalisation by channel $i$ in its proof), <https://doi.org/10.48550/arXiv.1012.0353>.
