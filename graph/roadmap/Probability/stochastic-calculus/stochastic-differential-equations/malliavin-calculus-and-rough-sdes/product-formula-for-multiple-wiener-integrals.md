# Product formula for multiple Wiener integrals

Let $W$ be an [isonormal Gaussian process](isonormal-gaussian-process-and-wiener-chaos.md) over a separable real Hilbert space $H$, on a complete probability space $(\Omega, \mathcal{F}, \mathbb{P})$. For an integer $n \ge 1$ let $H^{\otimes n}$ be the $n$-th Hilbert tensor power of $H$, let $S$ be the orthogonal projection of $H^{\otimes n}$ onto its closed subspace $H^{\odot n}$ of symmetric tensors, and let $H^{\otimes 0} = H^{\odot 0} = \mathbb{R}$ with $S(c) = c$.

**Multiple Wiener integrals.** Let $H_n(x; \sigma^2)$ be the Hermite polynomials with variance parameter, given by $\exp(\tau x - \frac12 \sigma^2 \tau^2) = \sum_{n \ge 0} \frac{\tau^n}{n!} H_n(x; \sigma^2)$. For $n \ge 0$ the multiple Wiener integral $I_n : H^{\odot n} \to L^2(\Omega, \mathcal{F}, \mathbb{P})$ is the continuous linear map with

$$I_n(h^{\otimes n}) = H_n\big(W(h); \|h\|_H^2\big) \qquad (h \in H).$$

There is exactly one such map, and $\mathbb{E}[I_n(f)^2] = n!\,\|f\|^2_{H^{\otimes n}}$ for $f \in H^{\odot n}$. In particular $I_0(c) = c$ and $I_1(h) = W(h)$.

**Contractions.** Let $p, q \ge 0$ and $0 \le r \le \min(p, q)$. The contraction $(f, g) \mapsto f \otimes_r g$ is the continuous bilinear map $H^{\otimes p} \times H^{\otimes q} \to H^{\otimes (p + q - 2r)}$ with

$$(u \otimes x) \otimes_r (v \otimes y) = \langle u, v \rangle_{H^{\otimes r}}\; x \otimes y \qquad \big(u, v \in H^{\otimes r},\ x \in H^{\otimes (p - r)},\ y \in H^{\otimes (q - r)}\big).$$

It satisfies $\|f \otimes_r g\| \le \|f\|\,\|g\|$, and $f \otimes_0 g = f \otimes g$.

**Theorem (product formula).** For all integers $p, q \ge 0$ and all $f \in H^{\odot p}$ and $g \in H^{\odot q}$, almost surely

$$I_p(f)\,I_q(g) = \sum_{r=0}^{\min(p, q)} r!\,\binom{p}{r}\binom{q}{r}\,I_{p + q - 2r}\big(S(f \otimes_r g)\big).$$

## Remarks

See [Products of Hermite scores split into lower orders with explicit contraction counts](../../../../Combinatorics/boolean-functions/hypercontractivity-moments-and-gaussian-analysis/hermite-raising-product-expansion.md) for the product of two Hermite polynomials in one variable.

## Expansion

**The maps $I_n$ exist.** For $n \ge 1$ the linear span of the powers $h^{\otimes n}$ is dense in $H^{\odot n}$: finite sums of elementary tensors are dense in $H^{\otimes n}$, the projection $S$ is continuous, and by polarisation

$$S(h_1 \otimes \dots \otimes h_n) = \frac{1}{2^n\,n!} \sum_{\varepsilon \in \{-1, 1\}^n} \varepsilon_1 \cdots \varepsilon_n\,(\varepsilon_1 h_1 + \dots + \varepsilon_n h_n)^{\otimes n}.$$

Since $\mathbb{E}[H_n(W(h); \|h\|^2)\,H_n(W(k); \|k\|^2)] = n!\,\langle h, k \rangle^n = n!\,\langle h^{\otimes n}, k^{\otimes n} \rangle$, a finite sum $\sum_i c_i\,H_n(W(h_i); \|h_i\|^2)$ has second moment $n!\,\|\sum_i c_i\,h_i^{\otimes n}\|^2$. So $I_n$ is well defined on the span and extends to $H^{\odot n}$ in exactly one way.

**The contractions exist.** Let $(e_i)$ be an orthonormal basis of $H^{\otimes r}$. Then $f = \sum_i e_i \otimes f_i$ and $g = \sum_i e_i \otimes g_i$ with $\sum_i \|f_i\|^2 = \|f\|^2$ and $\sum_i \|g_i\|^2 = \|g\|^2$. By the Cauchy–Schwarz inequality the series $f \otimes_r g = \sum_i f_i \otimes g_i$ converges absolutely, with norm at most $\|f\|\,\|g\|$. It is bilinear in $f$ and $g$ and has the required values by Parseval's identity. The linear span of the tensors $u \otimes x$ is dense in $H^{\otimes p}$, and that of the tensors $v \otimes y$ is dense in $H^{\otimes q}$, so there is only one such continuous bilinear map.

**Powers.** Let $h, k \in H$, $X = W(h)$ and $Y = W(k)$. For real $s$ and $t$ and an integer $m \ge 0$ let

$$Q_m(s, t) = H_m\big(sX + tY;\ s^2 \|h\|^2 + 2st\,\langle h, k \rangle + t^2 \|k\|^2\big).$$

This is a polynomial in $s$ and $t$, homogeneous of degree $m$, with random coefficients. Since $W(sh + tk) = sX + tY$ almost surely, and since $(sh + tk)^{\otimes m} = S\big((sh + tk)^{\otimes m}\big) = \sum_{j=0}^{m} \binom{m}{j} s^j t^{m-j}\,S(h^{\otimes j} \otimes k^{\otimes (m-j)})$, almost surely for all rational $s$ and $t$ and all $m$

$$Q_m(s, t) = I_m\big((sh + tk)^{\otimes m}\big) = \sum_{j=0}^{m} \binom{m}{j} s^j t^{m-j}\,I_m\big(S(h^{\otimes j} \otimes k^{\otimes (m-j)})\big).$$

Two polynomials that agree at all rational points have the same coefficients, so almost surely, for all $m$ and $j$, the coefficient of $s^j t^{m-j}$ in $Q_m$ is $\binom{m}{j}\,I_m(S(h^{\otimes j} \otimes k^{\otimes (m-j)}))$. On the other hand,

$$e^{sX - \frac12 s^2 \|h\|^2}\;e^{tY - \frac12 t^2 \|k\|^2} = e^{st \langle h, k \rangle}\;e^{(sX + tY) - \frac12 (s^2 \|h\|^2 + 2st \langle h, k \rangle + t^2 \|k\|^2)}$$

as formal power series in $s$ and $t$. The part of degree $m$ of the last factor is $Q_m(s, t)/m!$. The coefficients of $s^p t^q$ on the two sides give, almost surely,

$$\frac{I_p(h^{\otimes p})\,I_q(k^{\otimes q})}{p!\,q!} = \sum_{r=0}^{\min(p, q)} \frac{\langle h, k \rangle^r}{r!}\;\frac{I_{p+q-2r}\big(S(h^{\otimes (p-r)} \otimes k^{\otimes (q-r)})\big)}{(p-r)!\,(q-r)!}.$$

Since $h^{\otimes p} \otimes_r k^{\otimes q} = \langle h, k \rangle^r\,h^{\otimes (p-r)} \otimes k^{\otimes (q-r)}$ and $\frac{p!\,q!}{r!\,(p-r)!\,(q-r)!} = r!\,\binom{p}{r}\binom{q}{r}$, this is the theorem for $f = h^{\otimes p}$ and $g = k^{\otimes q}$. Here a power with exponent $0$ is $1$.

**General $f$ and $g$.** Both sides of the formula are bilinear in $(f, g)$, so the formula holds for finite linear combinations of powers. Both sides are continuous from $H^{\odot p} \times H^{\odot q}$ to $L^1(\mathbb{P})$: for the left side because $\mathbb{E}|I_p(f)\,I_q(g)| \le \sqrt{p!\,q!}\;\|f\|\,\|g\|$ by the Cauchy–Schwarz inequality, and for the right side because the contractions, $S$ and the maps $I_n$ are continuous. Linear combinations of powers are dense, so the formula holds for all $f$ and $g$.

This proof is not part of the statement.

- Source-check: look in Nualart's book for the product formula for multiple stochastic integrals, compare the statement with it, the normalisation of $I_n$ and the symmetrisation included, and give the place.

## Depends on

- [Isonormal Gaussian process and Wiener chaoses](isonormal-gaussian-process-and-wiener-chaos.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../../stochastic-processes/singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md): the Hermite polynomials $H_n(x; \sigma^2)$.
- [Completed Tensor Product](../../../../Analysis/hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md): the Hilbert tensor product of two spaces and its product bases.

## Proof depends on

- [Unique bounded extension of a bounded linear map from a dense subspace](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): it extends $I_n$ from the span of the powers $h^{\otimes n}$.
- [Parseval’s identity for a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Related topics

- [Nualart-Peccati fourth moment theorem](../wiener-space-densities-and-rough-limits/nualart-peccati-fourth-moment-theorem.md)

## Sources

- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its Applications, Springer (2006) (not read; unverified).
