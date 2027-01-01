# Maximum likelihood estimate of a log-affine model

Let $A \in \mathbb{Z}^{d \times m}$, let $\operatorname{row}(A) \subseteq \mathbb{R}^m$ be the real span of its rows and $\ker(A) \subseteq \mathbb{R}^m$ its real kernel, and let $c \in \mathbb{R}^m$. The *log-affine model* is

$$\mathcal{M}_{A,c} = \{p \in \mathbb{R}^m_{>0} : p_1 + \dots + p_m = 1,\ \log p - \log c \in \operatorname{row}(A)\},$$

with the logarithm taken in each coordinate. Usually all $c_j$ are positive; otherwise read $\log 0 = 0$ and $\log c_j = \log |c_j|$ for $c_j < 0$. A *maximum likelihood estimate* of $u \in \mathbb{R}^m$ in $\mathcal{M}_{A,c}$ is a $q \in \mathcal{M}_{A,c}$ with $\prod_j r_j^{u_j} \le \prod_j q_j^{u_j}$ for every $r \in \mathcal{M}_{A,c}$.

**Theorem.** Let $u \in \mathbb{R}^m$ have nonnegative coordinates, $u \ne 0$, and put $\bar u = u/(u_1 + \dots + u_m)$. If $p \in \mathcal{M}_{A,c}$ and $p - \bar u \in \ker(A)$, then $p$ is the only maximum likelihood estimate of $u$ in $\mathcal{M}_{A,c}$.

See [Birch's theorem for log-affine models](birch-s-theorem-for-log-affine-models.md) for the existence of such a point $p$ when $c$ has positive coordinates, $(1,\dots,1)\in\operatorname{row}(A)$ and $\bar u+\ker(A)$ contains a point with positive coordinates, and [Maximum likelihood estimation of log-affine models by detailed-balanced reaction networks](mle-of-log-affine-models-by-detailed-balanced-reaction-networks.md) for reaction networks that have it as a steady state under the same conditions.

## Proof sketch

For $q \in \mathcal{M}_{A,c}$ the vector $\log q - \log p$ lies in $\operatorname{row}(A)$, and $\bar u - p \in \ker(A)$. Hence

$$\sum_{j=1}^m \bar u_j(\log q_j - \log p_j) = \sum_{j=1}^m p_j(\log q_j - \log p_j) \le \sum_{j=1}^m (q_j - p_j) = 0,$$

with equality only if $q = p$, because $\log s \le s - 1$ for $s > 0$, with equality only at $s = 1$. Multiplying by $u_1 + \dots + u_m > 0$ and taking the exponential gives $\prod_j q_j^{u_j} \le \prod_j p_j^{u_j}$, with equality only if $q = p$.

## Sources

- Oskar Henriksson, Carlos Améndola, Jose Israel Rodriguez, Polly Y. Yu, "Maximum likelihood estimation of log-affine models using detailed-balanced reaction networks", *Journal of Mathematical Biology* 91(4) (2025), 34, Definition 2.1 and Theorem 2.5, <https://doi.org/10.1007/s00285-025-02262-5> (preprint arXiv:2411.07986).
