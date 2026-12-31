# Free semicircular families on the full Fock space

Let $H$ be a complex Hilbert space, with inner product linear in the second variable. The full Fock space of $H$ is the Hilbert space direct sum

$$
\mathcal F(H) = \mathbb C\,\Omega \oplus \bigoplus_{n \ge 1} H^{\otimes n}, \qquad \|\Omega\| = 1,
$$

where $H^{\otimes n}$ is the $n$-fold Hilbert space tensor power. The vector $\Omega$ is called the vacuum. For $h \in H$ let $\ell(h)$ be the left creation operator, the bounded operator on $\mathcal F(H)$ with

$$
\ell(h)\Omega = h, \qquad \ell(h)(h_1 \otimes \cdots \otimes h_n) = h \otimes h_1 \otimes \cdots \otimes h_n \qquad (n \ge 1,\ h_1, \dots, h_n \in H).
$$

Let $\varphi(a) = \langle \Omega, a\,\Omega \rangle$ be the vacuum state on the algebra $B(\mathcal F(H))$ of bounded operators; with it $B(\mathcal F(H))$ is a [$C^*$-probability space](free-convolution-and-asymptotic-freeness/c-star-probability-space-and-analytic-r-transform.md). Let $(e_i)_{i \in I}$ be an orthonormal family in $H$, and put

$$
s_i = \ell(e_i) + \ell(e_i)^* \qquad (i \in I).
$$

Then the self-adjoint elements $s_i$, $i \in I$, are [free](are-free.md) with respect to $\varphi$, and the [spectral distribution](free-convolution-and-asymptotic-freeness/spectral-distribution-of-a-self-adjoint-element.md) of each of them is the [semicircle distribution](../random-matrices/wigner-s-semicircle-law/semicircle-law.md) $\sigma$ on $[-2, 2]$: for every $i \in I$ and every $n \ge 0$,

$$
\varphi(s_i^n) = \int_{\mathbb R} x^n \, d\sigma(x).
$$

## Expansion

Proof. The adjoint of $\ell(h)$ satisfies $\ell(h)^*\Omega = 0$ and $\ell(h)^*(h_1 \otimes \cdots \otimes h_n) = \langle h, h_1 \rangle\, h_2 \otimes \cdots \otimes h_n$, which is read as $\langle h, h_1 \rangle\,\Omega$ for $n = 1$. In particular $\ell(e_i)^*\ell(e_i) = 1$. Define polynomials by $U_0 = 1$, $U_1 = x$ and $U_{m+1} = x\,U_m - U_{m-1}$ for $m \ge 1$. The polynomial $U_m$ is monic of degree $m$, so $(U_m)_{m \ge 0}$ is a basis of $\mathbb C[x]$.

*Step 1.* If $\ell(e_i)^* w = 0$, then $U_m(s_i)\,w = \ell(e_i)^m w$ for every $m \ge 0$. This is clear for $m = 0$, and $s_i w = \ell(e_i)w$ is the case $m = 1$. If it holds for $m - 1$ and $m$, with $m \ge 1$, then $\ell(e_i)^*\ell(e_i) = 1$ gives $s_i\,\ell(e_i)^m w = \ell(e_i)^{m+1}w + \ell(e_i)^{m-1}w$, so $U_{m+1}(s_i)\,w = \ell(e_i)^{m+1} w$.

*Step 2, the distribution.* Step 1 with $w = \Omega$ gives $U_m(s_i)\Omega = \ell(e_i)^m\Omega$, which is orthogonal to $\Omega$ for $m \ge 1$. So $\varphi(U_0(s_i)) = 1$ and $\varphi(U_m(s_i)) = 0$ for $m \ge 1$. The semicircle distribution has the same integrals: the substitution $x = 2\cos\theta$ with $0 < \theta < \pi$ gives $U_m(2\cos\theta) = \sin((m+1)\theta)/\sin\theta$, by induction on $m$ from the recursion, and

$$
\int U_m \, d\sigma = \frac{2}{\pi}\int_0^\pi \sin((m+1)\theta)\,\sin\theta \, d\theta,
$$

which is $1$ for $m = 0$ and $0$ for $m \ge 1$. Since the $U_m$ span $\mathbb C[x]$, it follows that $\varphi(p(s_i)) = \int p \, d\sigma$ for every polynomial $p$. The measure $\sigma$ has compact support, so it is the spectral distribution of $s_i$.

*Step 3, freeness.* Let $n \ge 1$, let $k(1), \dots, k(n) \in I$ with $k(j) \ne k(j+1)$ for $1 \le j < n$, and let $a_j$ be a polynomial in $s_{k(j)}$ with $\varphi(a_j) = 0$. Write $a_j$ as a linear combination of the $U_m(s_{k(j)})$, $m \ge 0$. By Step 2 the coefficient of $U_0$ is $\varphi(a_j) = 0$. So it is enough to show that $\varphi(a_1 \cdots a_n) = 0$ when $a_j = U_{m_j}(s_{k(j)})$ with $m_j \ge 1$ for every $j$. Put $w_{n+1} = \Omega$ and $w_j = a_j w_{j+1}$ for $j = n, n-1, \dots, 1$. Then $w_j = \ell(e_{k(j)})^{m_j} w_{j+1}$ for every $j$. For $j = n$ this is Step 1, because $\ell(e_{k(n)})^*\Omega = 0$. If it holds for $j + 1 \le n$, then $w_{j+1}$ lies in the range of $\ell(e_{k(j+1)})$, and $\ell(e_{k(j)})^*\ell(e_{k(j+1)}) = \langle e_{k(j)}, e_{k(j+1)} \rangle\,1 = 0$, so $\ell(e_{k(j)})^* w_{j+1} = 0$ and Step 1 gives it for $j$. Hence $w_1 = a_1 \cdots a_n\,\Omega$ lies in the range of $\ell(e_{k(1)})$, which is orthogonal to $\Omega$, and $\varphi(a_1 \cdots a_n) = 0$.

Steps 1 to 3 are a proof, and they are not part of the statement.

- Source-check: look in Voiculescu's article for the free semicircular family on the full Fock space, compare the statement with it and give the place.

## Depends on

- [Free random variables](are-free.md)
- [$C^*$-probability space](free-convolution-and-asymptotic-freeness/c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](free-convolution-and-asymptotic-freeness/spectral-distribution-of-a-self-adjoint-element.md)
- [Semicircle distribution](../random-matrices/wigner-s-semicircle-law/semicircle-law.md)

## Proof depends on

- [Free independence](is-freely-independent.md), for the condition checked in Step 3
- [Semicircle distribution](../random-matrices/wigner-s-semicircle-law/semicircle-law.md), for the density used in Step 2
- [Spectral distribution of a self-adjoint element](free-convolution-and-asymptotic-freeness/spectral-distribution-of-a-self-adjoint-element.md), for the uniqueness of the compactly supported measure with the given moments

## Sources

- D. Voiculescu, "Symmetries of some reduced free product $C^*$-algebras", in *Operator Algebras and their Connections with Topology and Ergodic Theory*, Lecture Notes in Mathematics 1132, Springer, 1985, 556–588 (not read; unverified).
