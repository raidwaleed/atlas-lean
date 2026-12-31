# Fourier transform of the Poisson kernel on the line

Let $y>0$, and let

$$
P_y(x)=\frac1\pi\,\frac{y}{x^2+y^2},\qquad x\in\mathbb R,
$$

be the [normalized Poisson kernel for the upper half-plane](robin-and-neumann-data-on-the-upper-half-plane/half-plane-poisson-kernel.md) at height $y$. For every $u\in\mathbb R$, the integral with respect to Lebesgue measure satisfies

$$
\int_{\mathbb R}e^{iux}P_y(x)\,dx=e^{-|u|y}.
$$

See [Fourier transform of a horizontal Poisson kernel slice](fourier-transform-of-a-poisson-kernel-slice.md) for the kernel on $\mathbb R^n$, and [Fourier transform of $e^{-|x|}$ on the line](fourier-transform-of-the-two-sided-exponential.md) for the transform in the other direction.

## Remarks

- The right-hand side is even in $u$, so the integral with $e^{-iux}$ in place of $e^{iux}$ has the same value.
- For $u=0$ this says that $P_y$ has integral one.

These remarks are not part of the formal statement.

## Proof sketch

The function $e^{-|x|}$ is continuous and integrable, and its [Fourier transform](fourier-transform-of-the-two-sided-exponential.md) $2/(1+u^2)$ is integrable, so Fourier inversion recovers $e^{-|x|}$ from it at every point: for every $u\in\mathbb R$

$$
\int_{\mathbb R}\frac{e^{iut}}{\pi(1+t^2)}\,dt=e^{-|u|}.
$$

The substitution $x=yt$ turns the integral of the statement into this one with $uy$ in place of $u$.

## Sources

- R. F. Bass, *Real Analysis for Graduate Students*, version 5.0, Exercise 24.4(2), p. 366, with (24.4), p. 354, and the Fourier transform (16.1), p. 161.

## Related topics

- [Fourier integral of the reciprocal quadratic](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/semicircle-estimate-and-cauchy-fourier-integral/fourier-integral-of-the-reciprocal-quadratic.md): the same integral without the factor $y/\pi$, evaluated by residues.
