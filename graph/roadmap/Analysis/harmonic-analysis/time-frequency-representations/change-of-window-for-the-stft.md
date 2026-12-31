# Change of window for the Short-Time Fourier Transform

Let $d\ge1$ and let $f,g,\phi\in L^2(\mathbb R^d)$ with $\|\phi\|_{L^2}=1$. Then the Short-Time Fourier Transforms satisfy, for every $z\in\mathbb R^{2d}$,

$$
|V_gf(z)|\le\int_{\mathbb R^{2d}}|V_\phi f(w)|\,|V_g\phi(z-w)|\,dw ,
$$

and the integral is finite. In short, $|V_gf|\le|V_\phi f|*|V_g\phi|$.

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)

## Proof depends on

- [STFT inversion formula and reproducing-kernel range](stft-inversion-and-reproducing-kernel.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md), for the square integrability of the transforms
- [Heisenberg commutation relations and Fourier intertwining](heisenberg-commutation-relations.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), with both exponents equal to $2$, for the finiteness of the integral

## Expansion

Compare the statement with the change of window in the cited book. No further steps need pages.

## Sources

- K. Gröchenig, [*Foundations of Time-Frequency Analysis*](https://doi.org/10.1007/978-1-4612-0003-1), Birkhäuser Boston, 2001, Chapter 12, §12.1 (not read; unverified), as background.

The statement in this form and its proof are derived here.
