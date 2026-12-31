# Summable local suprema of the Short-Time Fourier Transform on Feichtinger's algebra

Let $d \ge 1$ and write $Q = [0,1]^{2d}$. There is a constant $C_d > 0$ such that for all $f, g \in S_0(\mathbb R^d)$

$$
\sum_{k \in \mathbb Z^{2d}} \ \sup_{z \in k + Q} |V_g f(z)| \le C_d\, \|f\|_{S_0} \|g\|_{S_0},
$$

where $V_g f$ is the Short-Time Fourier Transform and $\|\cdot\|_{S_0}$ is the norm of Feichtinger's algebra taken with the Gaussian window $\phi(t) = 2^{d/4} e^{-\pi \|t\|^2}$.

Consequently, for every full-rank lattice $\Lambda \subset \mathbb R^{2d}$ the samples of $V_g f$ on $\Lambda$ are absolutely summable:

$$
\sum_{\lambda \in \Lambda} |V_g f(\lambda)| \le N_\Lambda\, C_d\, \|f\|_{S_0} \|g\|_{S_0}, \qquad N_\Lambda = \sup_{k \in \mathbb Z^{2d}} \#\bigl(\Lambda \cap (k + Q)\bigr) < \infty .
$$

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Feichtinger algebra](feichtinger-algebra.md)

## Proof depends on

- [Change of window for the Short-Time Fourier Transform](../time-frequency-representations/change-of-window-for-the-stft.md)
- [Summed local suprema of a convolution](local-suprema-of-a-convolution.md), for $m=2d$
- [STFT inversion formula and reproducing-kernel range](../time-frequency-representations/stft-inversion-and-reproducing-kernel.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](gaussian-stft-phase-space-localization.md)
- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)

## Expansion

The domination by a convolution and the bound for its local suprema have pages, listed above, and the statement follows from them. It remains to compare the statement with §12.1 of Gröchenig's book.

## Sources

- K. Gröchenig, [*Foundations of Time-Frequency Analysis*](https://doi.org/10.1007/978-1-4612-0003-1), Birkhäuser Boston, 2001, Chapter 12, §12.1 (not read; unverified), for Feichtinger's algebra and its Gaussian-window norm.

The main result is derived here.
