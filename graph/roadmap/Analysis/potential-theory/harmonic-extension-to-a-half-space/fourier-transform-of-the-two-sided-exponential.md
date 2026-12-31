# Fourier transform of $e^{-|x|}$ on the line

For every $u\in\mathbb R$, the integral with respect to Lebesgue measure satisfies

$$
\int_{\mathbb R}e^{iux}e^{-|x|}\,dx=\frac{2}{1+u^2}.
$$

See [Fourier transform of the Poisson kernel on the line](fourier-transform-of-the-poisson-kernel-on-the-line.md) for the transform in the other direction.

## Remarks

The right-hand side is even in $u$, so the integral with $e^{-iux}$ in place of $e^{iux}$ has the same value. This is not part of the formal statement.

## Proof sketch

Split the line at $0$. Then

$$
\int_{-\infty}^0e^{(iu+1)x}\,dx=\frac1{1+iu},\qquad\int_0^\infty e^{(iu-1)x}\,dx=\frac1{1-iu},
$$

and the sum of the two values is $2/(1+u^2)$.

## Sources

- R. F. Bass, *Real Analysis for Graduate Students*, version 5.0, Exercise 24.4(1), p. 366, with the Fourier transform (16.1), p. 161.
