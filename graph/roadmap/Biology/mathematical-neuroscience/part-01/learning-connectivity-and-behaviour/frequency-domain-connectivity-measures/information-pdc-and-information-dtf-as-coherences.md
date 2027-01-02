# Information PDC and information DTF as coherences

Let $E$ be a complex Hilbert space whose inner product is linear in the second argument, let $T\gt 0$, and let the circle $\mathbb R/T\mathbb Z$ carry its normalized Haar measure. Let $(w_k)$ be a family of vectors of $E$, indexed by a finite set of channels, whose Gram matrix $W$ with entries $W_{kl}=\langle w_l,w_k\rangle$ is positive definite. Let $x_k\in L^2(\mathbb R/T\mathbb Z;E)$ for each channel $k$, and let $A$ and $H$ be functions from the circle to the complex matrices indexed by the channels. Suppose that, for almost every $\omega$,

$$A(\omega)H(\omega)=I\qquad\text{and}\qquad x_k(\omega)=\sum_l H_{kl}(\omega)\,w_l\quad\text{for every channel }k.$$

For an integer $r$ let $(U_rf)(\omega)=e^{2\pi\mathrm i r\omega/T}f(\omega)$. For a channel $j$ let $V_j$ be the closed linear span in $L^2(\mathbb R/T\mathbb Z;E)$ of all $U_rx_k$ with $k\neq j$ and $r\in\mathbb Z$. Put

$$\eta_j=x_j-P_{V_j}x_j,\qquad \zeta_j=w_j-P_{\operatorname{span}\{w_k:\,k\neq j\}}w_j,$$

where $P$ denotes the orthogonal projection onto the subspace in its index. The coherence of two vectors $u,v\in E$ is $C_{u,v}=\langle v,u\rangle/(\lVert u\rVert\,\lVert v\rVert)$, with the value $0$ when $u$ or $v$ is zero.

**Theorem.** For all channels $i$ and $j$ and almost every $\omega$,

$$\iota\pi_{ij}(\omega)=C_{w_i,\,\eta_j(\omega)},\qquad \iota\gamma_{ij}(\omega)=C_{x_i(\omega),\,\zeta_j},\qquad \lVert\eta_j(\omega)\rVert^2=\frac1{(S(\omega)^{-1})_{jj}}.$$

Here $\iota\pi_{ij}(\omega)$ is the [information partial directed coherence](information-partial-directed-coherence.md) of the matrices $A(\omega)$ and $W$, $\iota\gamma_{ij}(\omega)$ is the [information directed transfer function](information-directed-transfer-function.md) of $H(\omega)$ and $W$, and $S(\omega)$ is the matrix with entries $S_{kl}(\omega)=\langle x_l(\omega),x_k(\omega)\rangle$.

See [Information PDC and information DTF as coherences of stationary processes](information-pdc-and-information-dtf-of-stationary-processes.md) for stationary signals, and [Information partial directed coherence and mutual information rate](information-partial-directed-coherence-and-mutual-information-rate.md) for Gaussian signals.

## Proof sketch

For almost every $\omega$ the matrix $S(\omega)=H(\omega)WH(\omega)^{H}$ is positive definite, $\eta_j(\omega)$ is orthogonal to $x_k(\omega)$ for $k\neq j$, and $x_j(\omega)-\eta_j(\omega)$ lies in the span of these $x_k(\omega)$. Hence

$$\eta_j(\omega)=\frac1{(S(\omega)^{-1})_{jj}}\sum_k(S(\omega)^{-1})_{jk}\,x_k(\omega),$$

which gives the third identity. If $u=\sum_kb_kx_k(\omega)$ is not zero, it follows that $C_{u,\eta_j(\omega)}=b_j/\bigl(\lVert u\rVert\sqrt{(S(\omega)^{-1})_{jj}}\bigr)$. For the first identity take $u=w_i=\sum_kA_{ik}(\omega)x_k(\omega)$ and use $S(\omega)^{-1}=A(\omega)^{H}W^{-1}A(\omega)$. For the second, apply the same argument to the family $(w_k)$ and the matrix $W$ in place of $(x_k(\omega))$ and $S(\omega)$, with $u=x_i(\omega)$.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Theorem 1 (PDC), Theorem 2 (DTF), Lemma 1 (inverse partial spectrum), <https://doi.org/10.48550/arXiv.1012.0353>.
