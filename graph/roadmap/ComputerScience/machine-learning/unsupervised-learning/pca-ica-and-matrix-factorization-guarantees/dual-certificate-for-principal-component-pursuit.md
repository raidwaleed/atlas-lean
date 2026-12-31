# Dual certificate for principal component pursuit

Let $L_0$ and $S_0$ be real $m \times n$ matrices, $m, n \ge 1$, and let $\lambda > 0$. Write $\|A\|$ for the largest singular value of a matrix $A$, $\|A\|_*$ for the sum of its singular values and $\|A\|_1$ for the sum of the absolute values of its entries. Let $r$ be the rank of $L_0$, let $L_0 = U D V^{\mathsf T}$ be a singular value decomposition in which $U$ and $V$ have $r$ orthonormal columns and $D$ is a diagonal $r \times r$ matrix with positive diagonal, and let

$$T = \{ U A^{\mathsf T} + B V^{\mathsf T} : A \in \mathbb{R}^{n \times r}, \ B \in \mathbb{R}^{m \times r} \} .$$

If $L_0 = 0$, then $r = 0$, and $U V^{\mathsf T} = 0$ and $T = \{0\}$. Let $\Omega$ be the set of the positions $(i, j)$ with $(S_0)_{ij} \ne 0$, and let $\operatorname{sgn}$ be the sign of a real number.

Suppose that the zero matrix is the only element of $T$ whose entries outside $\Omega$ are all zero, and that there is a real $m \times n$ matrix $W$ with the following properties:

- $U^{\mathsf T} W = 0$, $W V = 0$ and $\|W\| < 1$;
- $(U V^{\mathsf T} + W)_{ij} = \lambda \operatorname{sgn}((S_0)_{ij})$ for all $(i, j) \in \Omega$;
- $|(U V^{\mathsf T} + W)_{ij}| < \lambda$ for all $(i, j) \notin \Omega$.

Then $(L_0, S_0)$ is the unique minimizer of $\|L\|_* + \lambda \|S\|_1$ over all pairs $(L, S)$ of real $m \times n$ matrices with $L + S = L_0 + S_0$.

## Expansion

Let $H \ne 0$ and compare $(L_0 + H, S_0 - H)$ with $(L_0, S_0)$. Let $H'$ be the orthogonal projection of $H$ onto the orthogonal complement of $T$, for the inner product $\operatorname{tr}(A^{\mathsf T} B)$. The subgradient inequalities for the two norms, with subgradients chosen for $H$, together with the properties of $W$, show that the objective grows by at least

$$(1 - \|W\|) \, \|H'\|_* + \sum_{(i, j) \notin \Omega} \bigl( \lambda - |(U V^{\mathsf T} + W)_{ij}| \bigr) \, |H_{ij}| .$$

This is positive unless $H' = 0$ and the entries of $H$ outside $\Omega$ are zero. In that case $H$ is an element of $T$ whose entries outside $\Omega$ are zero, so $H = 0$, against the choice of $H$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Candès, Li, Ma and Wright for the lemma on dual certificates, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. J. Candès, X. Li, Y. Ma and J. Wright, "Robust principal component analysis?", *Journal of the ACM* 58(3) (2011), Article 11 (not read; unverified).
