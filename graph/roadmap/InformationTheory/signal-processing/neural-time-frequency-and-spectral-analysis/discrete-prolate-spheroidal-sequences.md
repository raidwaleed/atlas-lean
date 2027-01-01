# Slepian discrete prolate spheroidal sequences (DPSS)

Slepian's discrete prolate spheroidal sequences are orthonormal eigenvectors of a Toeplitz matrix with sinc entries, with a convention for their signs.

**Definition.** Let $N \ge 0$ be an integer, the sample length, and let $W$ be a real number, the half-bandwidth. The intended range is $N \ge 1$ and $0 < W < 1/2$, but the definition does not need it. The **spectral-concentration matrix** $T(N, W)$ is the real $N \times N$ Toeplitz matrix with the entries

$$
T(N, W)_{m,n} = \begin{cases} 2 W, & m = n, \\[4pt] \dfrac{\sin\bigl(2\pi W (m - n)\bigr)}{\pi (m - n)}, & m \ne n, \end{cases} \qquad m, n \in \{0, \dots, N - 1\}.
$$

Vectors $v^{(0)}, \dots, v^{(N-1)} \in \mathbb{R}^N$, with entries $v^{(k)}_n$ for $n \in \{0, \dots, N - 1\}$, are **discrete prolate spheroidal sequences (DPSS)** or **Slepian tapers** with the eigenvalues $\lambda_0, \dots, \lambda_{N-1} \in \mathbb{R}$ if

1. they are orthonormal;
2. $T(N, W)\,v^{(k)} = \lambda_k\,v^{(k)}$ for every $k$;
3. $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{N-1}$;
4. $\sum_{n=0}^{N-1} v^{(k)}_n > 0$ for every even $k$, and $\sum_{n=0}^{N-1} (N - 1 - 2n)\,v^{(k)}_n > 0$ for every odd $k$.

## Remarks

The source's claims beyond the statement above. The matrix $T(N, W)$ is symmetric, so $\mathbb{R}^N$ has an orthonormal basis of eigenvectors of $T(N, W)$, and its eigenvalues are real. Listed with multiplicity in non-increasing order they are written $\lambda_0(N, W) \ge \dots \ge \lambda_{N-1}(N, W)$.

Derived here: if the eigenvalues of $T(N, W)$ are pairwise distinct, items 1 to 3 determine each $v^{(k)}$ up to its sign, and item 4 allows at most one of the two signs.

For $N \ge 1$ and $0 < W < 1/2$ the eigenvalues [are pairwise distinct](slepian-spectral-concentration-optimality.md), and item 4, Slepian's convention, fixes the signs (Slepian 1978, Equation (17)). The sequences are then written $v^{(k)}(N, W)$.

They are mutually orthogonal data tapers for multitaper analysis, as in [Thomson's estimator](thomson-multitaper-spectral-estimator.md). Their centered Fourier transforms with a phase factor are the [discrete prolate spheroidal wave functions](discrete-prolate-spheroidal-wave-functions.md) (DPSWF).

## Sources

- D. Slepian, "Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V: The discrete case", *Bell System Technical Journal* 57(5) (1978), 1371–1430, Section 2.1, Equations (10)–(14), [doi:10.1002/j.1538-7305.1978.tb02104.x](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x).
- D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications: Multitaper and Conventional Univariate Techniques*, Cambridge University Press, 1993, Section 8.2–8.3, [doi:10.1017/CBO9780511622762](https://doi.org/10.1017/CBO9780511622762).
