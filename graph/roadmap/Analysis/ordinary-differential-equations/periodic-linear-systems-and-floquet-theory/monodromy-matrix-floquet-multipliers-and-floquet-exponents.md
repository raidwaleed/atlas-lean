# Monodromy matrix of a periodic linear system

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the [principal matrix solution](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md) of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$.

- The **monodromy matrix** at $t_0$ is $M(t_0) = \Pi(t_0 + T, t_0)$, the principal matrix solution after one period.

The [Floquet multipliers](floquet-multipliers-of-a-periodic-linear-system.md) of the system, and its [Floquet exponents](floquet-exponents-for-a-periodic-scaled-logarithm-of-the-monodromy-matrix.md) for a chosen periodic scaled logarithm of the monodromy matrix, are defined from the monodromy matrix on their own pages.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society (2012), <https://doi.org/10.1090/gsm/140> (not read; unverified); in the author's preliminary version, §3.6, the monodromy matrix (3.119) on p. 91.
