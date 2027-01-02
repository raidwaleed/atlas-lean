# Discrete prolate spheroidal wave functions

Let $N \ge 0$ be an integer and let $v^{(0)}, \dots, v^{(N-1)} \in \mathbb{R}^N$ be vectors with entries $v^{(k)}_n$ for $n \in \{0, \dots, N - 1\}$. In the intended case they are [discrete prolate spheroidal sequences](discrete-prolate-spheroidal-sequences.md), but the definition does not need this. For $k \in \{0, \dots, N - 1\}$ and a real frequency $f$ put

$$
U_k(f) = \epsilon_k \sum_{n=0}^{N-1} v^{(k)}_n\,e^{-2\pi i f (n - (N - 1)/2)}, \qquad \epsilon_k = \begin{cases} 1, & k \text{ even}, \\ i, & k \text{ odd}. \end{cases}
$$

The functions $U_k$ are the **discrete prolate spheroidal wave functions (DPSWF)** of the vectors $v^{(k)}$: their centered Fourier transforms, normalized by the phase factor $\epsilon_k$.

## Remarks

The source's claims beyond the statement above. The squared modulus $|U_k(f)|^2$ equals that of the plain [discrete-time Fourier transform](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/dtft.md) $\sum_{n=0}^{N-1} v^{(k)}_n\,e^{-2\pi i f n}$ of the sequence $v^{(k)}$, extended by zero. Derived here: $U_k(f)$ is $\epsilon_k\,e^{\pi i f (N - 1)}$ times that transform at $f$, so the two have the same modulus.

## Sources

- D. Slepian, "Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V: The discrete case", *Bell System Technical Journal* 57(5) (1978), 1371–1430, Section 2.1, Equation (11), [doi:10.1002/j.1538-7305.1978.tb02104.x](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x).
- D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications: Multitaper and Conventional Univariate Techniques*, Cambridge University Press, 1993, Section 8.2–8.3, [doi:10.1017/CBO9780511622762](https://doi.org/10.1017/CBO9780511622762).
