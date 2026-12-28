# Periodic Fourier spectral interpolation, differentiation and aliasing identity

Sampling a periodic function on an equispaced $N$-point grid folds high-frequency Fourier modes into resolved wavenumbers by an exact aliasing sum, and differentiating the resulting sampled Fourier sum multiplies each resolved mode by $i k$.

Let $N \ge 1$ and $M$ be natural numbers with $N \mid 2M$; the even grid $N = 2M \ge 2$ of the sources below is the special case. Let $x_j = 2\pi j / N$ ($j = 0, \dots, N - 1$) be equispaced nodes on $\mathbb{T} = [0, 2\pi)$, and let $u \in C^0(\mathbb{T})$ have absolutely convergent Fourier series $u(x) = \sum_{k \in \mathbb{Z}} \hat{u}_k e^{i k x}$. Define the discrete Fourier coefficients, truncated projection $P_N u$, and sampled Fourier sum $I_N u$ over the resolved frequency range $-M \le k \le M - 1$ by

$$
\tilde{u}_k = \frac{1}{N} \sum_{j=0}^{N-1} u(x_j) e^{-i k x_j}, \qquad (P_N u)(x) = \sum_{k = -M}^{M - 1} \hat{u}_k e^{i k x}, \qquad (I_N u)(x) = \sum_{k = -M}^{M - 1} \tilde{u}_k e^{i k x}.
$$

For $N = 2M$ the sum $I_N u$ is the trigonometric interpolant of $u$ at the nodes. In general the resolved range contains each residue class modulo $N$ exactly $2M/N$ times, so $(I_N u)(x_j) = (2M/N)\, u(x_j)$.

Then:

1. (**Exact aliasing identity**) for every $-M \le k \le M - 1$,

$$
\tilde{u}_k = \hat{u}_k + \sum_{m \in \mathbb{Z} \setminus \{0\}} \hat{u}_{k + m N};
$$

2. (**Orthogonality of truncation and aliasing errors**) in $L^2(\mathbb{T})$,

$$
\|u - I_N u\|_{L^2(\mathbb{T})}^2 = \|u - P_N u\|_{L^2(\mathbb{T})}^2 + \|P_N u - I_N u\|_{L^2(\mathbb{T})}^2;
$$

3. (**Spectral differentiation**) the derivative $(I_N u)'$ has Fourier coefficients $i k \tilde{u}_k$ for $-M \le k \le M - 1$, and the real-preserving symmetric spectral derivative operator $D_N u$ sets the coefficient of the unpaired boundary mode $k = -M$ (the Nyquist mode when $N = 2M$) to $0$ (corresponding to differentiating the symmetric split $\frac{1}{2}\tilde{u}_{-M}(e^{-iMx} + e^{iMx})$ at the grid nodes). If $u$ is real at the grid nodes, in particular if $u$ is real-valued, then $D_N u$ is real-valued everywhere.

## Sources

- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Sections 2.1.2–2.1.3, pp. 47–55.
- [L. N. Trefethen, *Spectral Methods in MATLAB*, SIAM, 2000](https://doi.org/10.1137/1.9780898719598), Chapter 3, pp. 17–26.
