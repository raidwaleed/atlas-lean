# Floquet multipliers of a periodic linear system

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0)$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, and let $M(t_0) = \Pi(t_0 + T, t_0)$ be the [monodromy matrix](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md) at $t_0$. The **Floquet multipliers** (characteristic multipliers) of the system at $t_0$ are the roots in $\mathbb{C}$ of the characteristic polynomial $\det(zI - M(t_0))$ of $M(t_0)$, regarded as a complex matrix, each repeated as often as its multiplicity as a root. Equivalently, they are the eigenvalues of $M(t_0)$ acting on $\mathbb{C}^n$, each repeated according to its algebraic multiplicity.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society (2012), <https://doi.org/10.1090/gsm/140> (not read; unverified); in the author's preliminary version, §3.6, the paragraph naming Floquet multipliers and Floquet exponents on p. 93.
