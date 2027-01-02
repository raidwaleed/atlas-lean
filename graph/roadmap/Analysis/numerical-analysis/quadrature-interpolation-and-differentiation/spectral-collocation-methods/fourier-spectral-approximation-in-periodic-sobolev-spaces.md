# Fourier spectral projection and interpolation estimates in periodic Sobolev spaces

Let $N \ge 2$ be an even integer, and let $P_N u(x) = \sum_{k = -N/2}^{N/2 - 1} \hat{u}_k e^{i k x}$ and $I_N u(x) = \sum_{k = -N/2}^{N/2 - 1} \tilde{u}_k e^{i k x}$ be the truncated Fourier projection and equispaced trigonometric interpolant on $\mathbb{T} = [0, 2\pi)$, where $\hat{u}_k$ are the Fourier coefficients of $u$ and $\tilde{u}_k = \frac{1}{N} \sum_{j=0}^{N-1} u(x_j) e^{-i k x_j}$ with $x_j = 2\pi j / N$. Equip the periodic Sobolev space $H^s(\mathbb{T})$ ($s \ge 0$) with seminorm $|u|_{H^s(\mathbb{T})}^2 = 2\pi \sum_{k \in \mathbb{Z}} |k|^{2s} |\hat{u}_k|^2$, where $0^0 = 1$, and norm $\|u\|_{H^s(\mathbb{T})}^2 = 2\pi \sum_{k \in \mathbb{Z}} (1 + k^2)^s |\hat{u}_k|^2$. The space $H^s(\mathbb{T})$ consists of the $u \in L^2(\mathbb{T})$ for which the series in the seminorm converges. For $u \in H^s(\mathbb{T})$ with $s > 1/2$, the values $u(x_j)$ are those of the continuous representative of $u$.

1. (**Fourier projection bound**) For all real $0 \le \ell \le s$ and every $u \in H^s(\mathbb{T})$,

$$
|u - P_N u|_{H^\ell(\mathbb{T})} \le \Bigl(\frac{N}{2}\Bigr)^{\ell - s} |u|_{H^s(\mathbb{T})}.
$$

2. (**Trigonometric interpolation bound**) For all real $s > 1 / 2$ and $0 \le \ell \le s$, there exists $C = C(s) > 0$, depending only on $s$, such that for every $u \in H^s(\mathbb{T})$,

$$
\|u - I_N u\|_{H^\ell(\mathbb{T})} \le C \, N^{\ell - s} |u|_{H^s(\mathbb{T})}.
$$

If $u \in C^\infty(\mathbb{T})$, then for every real $\ell \ge 0$ both $\|u - P_N u\|_{H^\ell(\mathbb{T})}$ and $\|u - I_N u\|_{H^\ell(\mathbb{T})}$ are $O(N^{-m})$ for every $m > 0$ (spectral accuracy).

Let $\alpha > 0$, and suppose that the $2\pi$-periodic function $u$ on $\mathbb{R}$ extends to a holomorphic function on the horizontal strip $|\operatorname{Im} z| < \alpha$. Then $\|u - I_N u\|_{L^2(\mathbb{T})} = O(e^{-(\alpha - \varepsilon) N / 2})$ for every $\varepsilon > 0$. If the extension is bounded on the strip, then $\|u - I_N u\|_{L^2(\mathbb{T})} = O(e^{-\alpha N / 2})$.

## Proof sketch

The proof uses [Periodic Fourier spectral interpolation, differentiation and aliasing identity](periodic-fourier-spectral-differentiation-and-aliasing.md).

## Sources

- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Section 5.1.2, p. 269, and Section 5.1.3, p. 272.
