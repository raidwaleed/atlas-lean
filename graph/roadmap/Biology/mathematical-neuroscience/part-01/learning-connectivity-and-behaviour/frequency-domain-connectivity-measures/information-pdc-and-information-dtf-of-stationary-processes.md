# Information PDC and information DTF as coherences of stationary processes

**Setting.** Let $\mathbf x(n)=[x_1(n),\dots,x_K(n)]^{\top}$, $n\in\mathbb Z$, be a real or complex zero-mean wide-sense stationary signal, for example local field potentials or EEG from $K$ brain areas, with autoregressive and moving-average representations

$$\mathbf x(n)=\sum_{l\ge1}\mathbf A(l)\mathbf x(n-l)+\mathbf w(n)=\sum_{l\ge0}\mathbf H(l)\mathbf w(n-l),$$

whose series converge in mean square. The innovations $\mathbf w(n)$ have mean zero, are uncorrelated at different times and have the same positive definite covariance matrix $\boldsymbol\Sigma_{\mathbf w}=(\sigma_{ij})$. Put

$$\bar A(\omega)=I-\sum_{l\ge1}\mathbf A(l)e^{-\mathrm j\omega l},\qquad \bar H(\omega)=\sum_{l\ge0}\mathbf H(l)e^{-\mathrm j\omega l}\qquad(-\pi\le\omega\le\pi).$$

The second series converges in $L^2$ and the first in measure, since the two series of the setting converge in mean square, and $\bar A(\omega)\bar H(\omega)=I$ for almost every $\omega$. Let $\iota\pi_{ij}(\omega)$ be the information partial directed coherence of the matrices $\bar A(\omega)$ and $\boldsymbol\Sigma_{\mathbf w}$, and $\iota\gamma_{ij}(\omega)$ the information directed transfer function of $\bar H(\omega)$ and $\boldsymbol\Sigma_{\mathbf w}$.

For a set $\mathcal V$ of square-integrable random variables let $\hat{\mathbf E}[u\mid\mathcal V]$ be the wide-sense conditional expectation, that is, the orthogonal projection of $u$ in $L^2$ onto the closed linear span of $\mathcal V$. All spans are taken over the complex numbers; for real variables $u$ and $\mathcal V$ the real span gives the same projection. Let

$$\eta_j(n)=x_j(n)-\hat{\mathbf E}[x_j(n)\mid x_l(m),\ l\neq j,\ m\in\mathbb Z],\qquad \zeta_j(n)=w_j(n)-\hat{\mathbf E}[w_j(n)\mid w_l(n),\ l\neq j]$$

be the partialized process of $x_j$ and the partialized innovation, and let $\rho_{jj}$ be the variance of $\zeta_j(n)$.

For jointly stationary zero-mean processes $u$ and $v$ with spectral densities let $S_{uv}$ be the cross-spectral density, so that $\mathbf E[u(n+h)\overline{v(n)}]=\frac1{2\pi}\int_{-\pi}^{\pi}S_{uv}(\omega)e^{\mathrm j\omega h}\,d\omega$ for every integer $h$. The coherence of $u$ and $v$ is $C_{uv}(\omega)=S_{uv}(\omega)/\sqrt{S_{uu}(\omega)S_{vv}(\omega)}$ at the frequencies at which $S_{uu}$ and $S_{vv}$ are positive.

**Theorem.** Let $i$ and $j$ be channels. For almost every $\omega$ the spectral densities of $w_i$, $\eta_j$, $x_i$ and $\zeta_j$ are positive, and

$$\iota\pi_{ij}(\omega)=C_{w_i\eta_j}(\omega),\qquad \iota\gamma_{ij}(\omega)=C_{x_i\zeta_j}(\omega).$$

Moreover $\rho_{jj}=1/(\boldsymbol\Sigma_{\mathbf w}^{-1})_{jj}$ and, with $\bar{\mathbf a}_j=(\bar A_{1j},\dots,\bar A_{Kj})^{\top}$ and $\bar{\mathbf h}_i=(\bar H_{i1},\dots,\bar H_{iK})^{\top}$, for almost every $\omega$,

$$\iota\pi_{ij}(\omega)=\frac{\bar A_{ij}(\omega)\,\sigma_{ii}^{-1/2}}{\sqrt{\bar{\mathbf a}_j^H(\omega)\boldsymbol\Sigma_{\mathbf w}^{-1}\bar{\mathbf a}_j(\omega)}},\qquad \iota\gamma_{ij}(\omega)=\frac{\bar H_{ij}(\omega)\,\rho_{jj}^{1/2}}{\sqrt{S_{x_ix_i}(\omega)}},$$

where $S_{x_ix_i}=\bar{\mathbf h}_i^{\top}\boldsymbol\Sigma_{\mathbf w}\overline{\bar{\mathbf h}_i}$. For a real signal this is $\bar{\mathbf h}_i^H\boldsymbol\Sigma_{\mathbf w}\bar{\mathbf h}_i$.

All this also holds at every $\omega$ at which both series converge, with their sums as $\bar A(\omega)$ and $\bar H(\omega)$ and with the spectral densities formed from these values. If the entries of the $\mathbf A(l)$ and of the $\mathbf H(l)$ are absolutely summable over $l$, this is every $\omega$, and the spectral densities are continuous.

## Remarks

The source's claims beyond the statement above. The source writes the projections as conditional expectations (Section 3.1). It describes the partialized process as the residue of a projection and computes its spectrum with a Wiener filter, and its proofs use only that the residuals are orthogonal to the conditioning variables. It reads $\iota\pi_{ij}$ as a measure of what the innovation of channel $i$ shares with what is unique to channel $j$ (direct influence, of Granger type), and $\iota\gamma_{ij}$ as a measure of what channel $i$ shares with the new information injected at channel $j$ (total influence, direct and indirect). Both measures are normalised by the full covariance matrix $\boldsymbol\Sigma_{\mathbf w}$ of the innovations, not by its diagonal or by the identity. With these the identities can fail for correlated innovations: for $\mathbf x=\mathbf w$ with two channels of variance $1$ and covariance $r\ne0$, one has $C_{w_1\eta_1}=C_{x_1\zeta_1}=\sqrt{1-|r|^2}$, while the two formulas with $I$ in place of $\boldsymbol\Sigma_{\mathbf w}$ give $1$.

With literal conditional expectations the theorem can fail for signals that are not Gaussian. Take $\mathbf x=\mathbf w$ with independent $w_1(n)$ of law $N(0,1)$ and $w_2(n)=w_1(n)^2-1$. Then $\boldsymbol\Sigma_{\mathbf w}=\mathrm{diag}(1,2)$, $\rho_{22}=2$ and $\iota\pi_{22}=\iota\gamma_{22}=1$. But $\mathbf E[w_2(n)\mid w_1(n)]=w_2(n)$, so with conditional expectations both residuals of the second channel would be $0$, and their coherences with $w_2$ and $x_2$ would not be defined. For zero-mean jointly Gaussian variables that are real, or complex and jointly proper, the two notions coincide.

## Depends on

- [Information partial directed coherence](information-partial-directed-coherence.md), for $\iota\pi_{ij}$
- [Information directed transfer function](information-directed-transfer-function.md), for $\iota\gamma_{ij}$

## Proof depends on

- [Information PDC and information DTF as coherences](information-pdc-and-information-dtf-as-coherences.md), for the same identities in spectral coordinates

## Proof sketch

The reduction to spectral coordinates is derived here. The partial sums of the moving-average series are Cauchy in mean square and $\boldsymbol\Sigma_{\mathbf w}$ is positive definite, so the partial sums of $\bar H$ converge in $L^2$. The autoregressive representation gives $\bar A_N\bar H\to I$ in $L^2$ for the partial sums $\bar A_N$ of $\bar A$. Along a subsequence this holds almost everywhere, so $\bar H$ is invertible almost everywhere, and $\bar A_N=(\bar A_N\bar H)\bar H^{-1}\to\bar H^{-1}$ in measure. Hence $\bar A\bar H=I$ almost everywhere.

All spans are taken over the complex numbers, also for real signals; there the projections are the real ones, since the real and the complex span have the same projection of a real variable. Let $E$ be the complex span of the variables $w_1(0),\dots,w_K(0)$ with the inner product $\langle u,v\rangle=\mathbf E[\bar u v]$. The closed complex linear span of all $w_k(n)$ is mapped isometrically onto $L^2(\mathbb R/2\pi\mathbb Z;E)$, with the normalized Haar measure, when $w_k(n)$ is sent to the function $e^{\mathrm j\omega n}w_k(0)$. The variable $x_k(n)$ goes to $e^{\mathrm j\omega n}\sum_l\bar H_{kl}(\omega)w_l(0)$, a shift in time to the multiplication by $e^{\mathrm j\omega}$, and $S_{uv}(\omega)$ is the inner product $\langle v(\omega),u(\omega)\rangle$ of the images of $u(0)$ and $v(0)$. So the residuals $\eta_j$ and $\zeta_j$ go to the residuals of the theorem in spectral coordinates, which gives both identities and the spectral identity $S_{\eta_j\eta_j}(\omega)^{-1}=\bar{\mathbf a}_j^H(\omega)\boldsymbol\Sigma_{\mathbf w}^{-1}\bar{\mathbf a}_j(\omega)$.

For single frequencies read both series as power series in $z=e^{-\mathrm j\omega}$. For $|z|\lt1$ the relation $\bar A_N\bar H\to I$ in the Hardy space $H^2$ gives $\bar A_N(z)\bar H(z)\to I$, so $\bar H(z)$ is invertible, the first series converges at $z$ and $\bar A(z)\bar H(z)=I$. At a point of the circle at which both series converge, Abel's theorem for each of them gives $\bar A\bar H=I$ there. So $\bar H(\omega)$ is invertible at such a frequency. With $x_k(\omega)=\sum_l\bar H_{kl}(\omega)w_l(0)$ and with the residual $\eta_j(\omega)$ of $x_j(\omega)$ after projection onto the span of the other $x_k(\omega)$ in $E$, the computation in $E$ on the page in spectral coordinates gives the identities there. If the coefficients of both series are absolutely summable, both sums are continuous, and so are the spectral densities.

## Expansion

- Compare the conditions on the two series above with those of Section 2 of the source.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Section 2 (autoregressive and moving-average model, definitions of $\iota$PDC and $\iota$DTF), Section 3.1 (partialized processes), Theorem 1 (PDC), Theorem 2 (DTF), Lemma 1 (inverse partial spectrum), <https://doi.org/10.48550/arXiv.1012.0353>.

The form of the theorem for series that converge in mean square is derived here.
