# Unstable direction at the prey-only equilibrium under inducible defence

In the [predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md), assume $\xi > \delta$ and $0 < m < \xi/\delta - 1$. Then the derivative of the right-hand side of the system at $(1, 0)$ is the linear map of the matrix

$$\begin{pmatrix} -1 & -\frac{1}{m+1} \\ 0 & \frac{\xi}{m+1} - \delta \end{pmatrix}.$$

This matrix has an eigenvalue with positive real part.

See also [Predator invasion threshold in a predator–prey model with inducible defence](predator-invasion-threshold-under-inducible-defence.md) and [Stability of the prey-only equilibrium under inducible defence](stability-of-the-prey-only-equilibrium-under-inducible-defence.md).

## Proof sketch

(outline; not compared with the source's proof)

The defence factor equals $1$ at $v=0$, so it does not affect invasion at $E_1=(1,0)$. There the Jacobian is triangular, with eigenvalues $-1$ and $\xi/(m+1)-\delta$, and the second eigenvalue crosses zero at $m_{tc}=\xi/\delta-1$.

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2 (system (eq:det1), Theorems 2.1–2.2), <https://doi.org/10.48550/arXiv.2411.10551>.
