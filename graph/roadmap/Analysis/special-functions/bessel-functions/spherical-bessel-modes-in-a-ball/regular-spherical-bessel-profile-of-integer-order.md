# Regular spherical Bessel profile of integer order

For an integer $\ell\ge0$, the first-kind spherical Bessel function $j_\ell:\mathbb R\to\mathbb C$ is

$$j_\ell(s)=\sqrt{\frac{\pi}{2s}}\,J_{\ell+1/2}(s)\qquad(s>0),$$

where $J_\nu$ is the [Bessel function of the first kind](../bessel-j.md). For $s\le0$ the value is $0$, by convention.

## Remarks

The source's claims beyond the statement above.

The spherical Bessel equation in the positive, dimensionless argument $s$ is

$$s^2F''(s)+2sF'(s)+\bigl(s^2-\ell(\ell+1)\bigr)F(s)=0.$$

Primes, also in $j_\ell'$, denote differentiation in $s$. On $s>0$ the function $j_\ell$ solves this equation: see [Regular spherical Bessel functions solve the spherical Bessel equation](spherical-bessel-functions-solve-the-spherical-bessel-equation.md). On $s>0$ the normalization above selects the regular radial solution, not just its span: it extends continuously to $s=0$ from the right. For $\ell=0$ the value $0$ at $s=0$ is not the limit of $j_0(s)$ as $s\downarrow0$, which is $1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=279), second edition, (10.56), printed p. 267, for the normalization.
- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=284), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.1.4, p. 274, (8.1.20) at unit spectral parameter and the paragraph identifying the first- and second-kind spherical Bessel solutions.
