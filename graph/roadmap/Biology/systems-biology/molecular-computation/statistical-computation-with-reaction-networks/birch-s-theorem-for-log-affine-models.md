# Birch's theorem for log-affine models

Let $A \in \mathbb{Z}^{d \times m}$ be a matrix whose real row span $\operatorname{row}(A) \subseteq \mathbb{R}^m$ contains $\mathbb{1} = (1, \dots, 1)$, let $\ker(A) \subseteq \mathbb{R}^m$ be its real kernel, and let $c \in \mathbb{R}^m_{>0}$. With the logarithm taken in each coordinate, let

$$\mathcal{X}_{A,c} = \{x \in \mathbb{R}^m_{>0} : \log x - \log c \in \operatorname{row}(A)\}$$

be the scaled positive toric variety of $A$ and $c$. Let $u \in \mathbb{R}^m_{\ge 0} \setminus \{0\}$ and $\bar u = u/(u_1 + \dots + u_m)$.

**Theorem (Birch).** Suppose that $\bar u + \ker(A)$ contains a point with positive coordinates. Then there is exactly one $\hat p$ in the closure of $\mathcal{X}_{A,c}$ in $\mathbb{R}^m$ with $A \hat p = A \bar u$. All coordinates of $\hat p$ are positive, and their sum is $1$.

So $\hat p$ is a point of the log-affine model $\mathcal{M}_{A,c}$, the set of the points of $\mathcal{X}_{A,c}$ whose coordinates have the sum $1$, with $\hat p - \bar u \in \ker(A)$, and it is the only maximum likelihood estimate of $u$ in this model, by the page [Maximum likelihood estimate of a log-affine model](maximum-likelihood-estimate-of-a-log-affine-model.md). See [Maximum likelihood estimation of log-affine models by detailed-balanced reaction networks](mle-of-log-affine-models-by-detailed-balanced-reaction-networks.md) for reaction networks that have $\hat p$ as a steady state.

## Proof sketch

*Existence.* Let $b \in \bar u + \ker(A)$ have positive coordinates. The existence part of Birch's theorem for the subspace $\ker(A)$ gives $\hat p \in \mathbb{R}^m_{>0}$ with $\hat p - b \in \ker(A)$ and $\log \hat p - \log c$ orthogonal to $\ker(A)$, that is, in $\operatorname{row}(A)$. So $\hat p \in \mathcal{X}_{A,c}$ and $A \hat p = A \bar u$. Since $\mathbb{1} \in \operatorname{row}(A)$, the coordinates of $\hat p$ have the same sum as those of $\bar u$, which is $1$.

*Uniqueness in the closure.* Let $p$ be the limit of points $x^k \in \mathcal{X}_{A,c}$, with $A p = A \bar u$. Then $p \ge 0$, $p - \hat p \in \ker(A)$ and $\log x^k - \log \hat p \in \operatorname{row}(A)$, so

$$\sum_{j=1}^m (p_j - \hat p_j)(\log x^k_j - \log \hat p_j) = 0 \qquad \text{for every } k.$$

If $p_j > 0$, the term of $j$ tends to $(p_j - \hat p_j)(\log p_j - \log \hat p_j) \ge 0$. If $p_j = 0$, it tends to $+\infty$. Since the sum is $0$ for every $k$, no $p_j$ is $0$, and every limit is $0$. So $p = \hat p$.

## Depends on

None.

## Proof depends on

- [Birch's theorem, existence](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-pos-sub-mem-log-orthogonal.md), for the existence of $\hat p$

## Sources

- Oskar Henriksson, Carlos Améndola, Jose Israel Rodriguez, Polly Y. Yu, "Maximum likelihood estimation of log-affine models using detailed-balanced reaction networks", *Journal of Mathematical Biology* 91(4) (2025), 34, Definition 2.1 and Theorem 2.5 (Birch's theorem), <https://doi.org/10.1007/s00285-025-02262-5> (preprint arXiv:2411.07986).
