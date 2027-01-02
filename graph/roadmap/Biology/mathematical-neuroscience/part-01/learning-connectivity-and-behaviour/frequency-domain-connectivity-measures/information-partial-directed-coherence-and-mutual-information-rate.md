# Information partial directed coherence and mutual information rate

**Setting.** Let $\mathbf x(n)=[x_1(n),\dots,x_K(n)]^{\top}$, $n\in\mathbb Z$, be a real zero-mean stationary Gaussian signal, with autoregressive and moving-average representations with real coefficient matrices

$$\mathbf x(n)=\sum_{l\ge1}\mathbf A(l)\mathbf x(n-l)+\mathbf w(n)=\sum_{l\ge0}\mathbf H(l)\mathbf w(n-l),$$

whose series converge in mean square. The innovations $\mathbf w(n)$ have mean zero, are uncorrelated at different times and have the same positive definite covariance matrix $\boldsymbol\Sigma_{\mathbf w}=(\sigma_{ij})$. Put

$$\bar A(\omega)=I-\sum_{l\ge1}\mathbf A(l)e^{-\mathrm j\omega l},\qquad \bar H(\omega)=\sum_{l\ge0}\mathbf H(l)e^{-\mathrm j\omega l}\qquad(-\pi\le\omega\le\pi).$$

The second series converges in $L^2$ and the first in measure, since the two series of the setting converge in mean square, and $\bar A(\omega)\bar H(\omega)=I$ for almost every $\omega$. Let $\iota\pi_{ij}(\omega)$ be the information partial directed coherence of the matrices $\bar A(\omega)$ and $\boldsymbol\Sigma_{\mathbf w}$, and $\iota\gamma_{ij}(\omega)$ the information directed transfer function of $\bar H(\omega)$ and $\boldsymbol\Sigma_{\mathbf w}$. Let

$$\eta_j(n)=x_j(n)-\mathbf E[x_j(n)\mid x_l(m),\ l\neq j,\ m\in\mathbb Z],\qquad \zeta_j(n)=w_j(n)-\mathbf E[w_j(n)\mid w_l(n),\ l\neq j].$$

As $\mathbf x$ is real and Gaussian, these conditional expectations are the orthogonal projections in $L^2$ onto the closed linear spans of the conditioning variables.

The mutual information rate of two real processes $u$ and $v$ is $\mathrm{MIR}(u,v)=\lim_{N\to\infty}\frac1N I\bigl(u(1),\dots,u(N);\,v(1),\dots,v(N)\bigr)$ when this limit exists in $[0,\infty]$, where $I$ is the mutual information in nats.

**Theorem.** For all channels $i$ and $j$ both rates exist, and

$$\mathrm{MIR}(w_i,\eta_j)=-\frac1{4\pi}\int_{-\pi}^{\pi}\log\big(1-|\iota\pi_{ij}(\omega)|^2\big)\,d\omega,\qquad \mathrm{MIR}(x_i,\zeta_j)=-\frac1{4\pi}\int_{-\pi}^{\pi}\log\big(1-|\iota\gamma_{ij}(\omega)|^2\big)\,d\omega .$$

Here $\log 0=-\infty$, and both sides may be infinite.

## Depends on

- [Information partial directed coherence](information-partial-directed-coherence.md), for $\iota\pi_{ij}$
- [Information directed transfer function](information-directed-transfer-function.md), for $\iota\gamma_{ij}$

## Proof depends on

- [Information PDC and information DTF as coherences of stationary processes](information-pdc-and-information-dtf-of-stationary-processes.md), for the coherences of $w_i$ with $\eta_j$ and of $x_i$ with $\zeta_j$

## Proof sketch

For each of the two pairs $(u,v)$ of processes in the theorem, the Gelfand–Yaglom formula gives the mutual information rate as $-\frac1{4\pi}\int_{-\pi}^{\pi}\log(1-|C_{uv}(\omega)|^2)\,d\omega$, where $C_{uv}$ is the coherence of $u$ and $v$. The coherence of $w_i$ and $\eta_j$ is $\iota\pi_{ij}$, and that of $x_i$ and $\zeta_j$ is $\iota\gamma_{ij}$, so the contribution of the frequency $\omega$ to the two rates depends on $|\iota\pi_{ij}(\omega)|^2$ and on $|\iota\gamma_{ij}(\omega)|^2$ alone.

That the formula applies under the conditions above is derived here. For a zero-mean stationary Gaussian vector process whose spectral measure has an integrable density matrix $f$, normalised as on the page on stationary processes, the determinant of the one-step prediction error is $\exp\bigl(\frac1{2\pi}\int_{-\pi}^{\pi}\log\det f(\omega)\,d\omega\bigr)$, also when the integral is $-\infty$. The determinant of the covariance matrix of $N$ consecutive samples is the product of the determinants of the prediction errors from the last $0,1,\dots,N-1$ samples, and these tend to the determinant of the one-step prediction error. So $\frac1N$ times the logarithm of the determinant of this covariance matrix tends to $\frac1{2\pi}\int_{-\pi}^{\pi}\log\det f(\omega)\,d\omega$. For two processes $u$ and $v$ the mutual information of $N$ samples is $\frac12\log(\det R_u\det R_v/\det R_{(u,v)})$ with the covariance matrices of the samples of $u$, of $v$ and of both, and it is infinite when $R_{(u,v)}$ is singular and $R_u$, $R_v$ are not. If $\log S_{uu}$ and $\log S_{vv}$ are integrable, division by $N$ gives the formula, since the density matrix of $(u,v)$ has the determinant $S_{uu}S_{vv}(1-|C_{uv}|^2)$. The spectral densities of $w_i$ and $\zeta_j$ are positive constants. Let $S$ be the spectral density matrix of $\mathbf x$. The innovation $\mathbf w(n)$ is orthogonal to $\mathbf x(m)$ for $m\lt n$, and $\mathbf x(n)-\mathbf w(n)$ lies in the closed linear span of the components of these $\mathbf x(m)$. So $\mathbf w(n)$ is the one-step prediction error of $\mathbf x$, and $\frac1{2\pi}\int_{-\pi}^{\pi}\log\det S(\omega)\,d\omega=\log\det\boldsymbol\Sigma_{\mathbf w}$ is finite. The spectral density of $\eta_j$ is $1/(S^{-1})_{jj}=\det S/\det S^{(j)}$, where $S^{(j)}$ is $S$ without row and column $j$, and $\det S^{(j)}=1$ for one channel. By Hadamard's inequality $\log\det S^{(j)}\le\sum_{k\ne j}S_{kk}$, so the logarithm of this density is bounded below by an integrable function. The density is at most that of $x_j$, which is integrable. Hence the logarithms of the spectral densities of $\eta_j$ and $x_j$ are integrable for every $j$.

## Expansion

- Compare the class of signals above with the hypotheses of Theorem 3 and of Corollaries 1 and 2 of the source.
- State the Gelfand–Yaglom formula for two real stationary Gaussian processes on a page of its own.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Section 2 (autoregressive model, definitions of $\iota$PDC and $\iota$DTF), Corollary 1 (PDC), Corollary 2 (DTF), Theorem 3 (Gelfand–Yaglom), <https://doi.org/10.48550/arXiv.1012.0353>.

The form of the theorem for real signals and series that converge in mean square is derived here.
