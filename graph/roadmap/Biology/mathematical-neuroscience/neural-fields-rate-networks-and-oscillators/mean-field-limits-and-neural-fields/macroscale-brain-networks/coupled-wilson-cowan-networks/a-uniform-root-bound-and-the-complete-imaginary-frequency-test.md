# A uniform root bound and the complete imaginary-frequency test

Let $T,D,d,\beta$ be real numbers with $\beta\ne 0$, $T+\beta<0$ and $D+\beta d>0$. For
$z\in\mathbb C$, $\tau\ge 0$ and $y\in\mathbb R$, put

$$
\begin{aligned}
P(z)&=z^2-Tz+D, & Q(z)&=\beta(z-d),\\
f_\tau(z)&=P(z)-Q(z)e^{-\tau z}, & F(y)&=y^2+(T^2-2D-\beta^2)y+D^2-\beta^2d^2.
\end{aligned}
$$

Both roots of $f_0$ have negative real part. For every $\tau\ge 0$, zero is not a root of
$f_\tau$, and every root $z$ with $\operatorname{Re}z\ge 0$ satisfies the same bound

$$
|z|\le \frac{A+\sqrt{A^2+4B}}{2},\qquad A=|T|+|\beta|,\quad B=|D|+|\beta d|.
$$

For each $\omega>0$, the point $i\omega$ is a root of $f_\tau$ for some $\tau\ge 0$ if and
only if $F(\omega^2)=0$. In that case there is a unique $\theta\in(0,2\pi)$ with
$e^{i\theta}=Q(i\omega)/P(i\omega)$. The nonnegative delays giving this root are exactly

$$
\tau=\frac{\theta+2\pi n}{\omega},\qquad n=0,1,2,\ldots .
$$

In particular the least such delay is strictly positive.

## Depends on

- [Complex exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)

## Proof depends on

- [Routh–Hurwitz criterion for planar systems](../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-stable-iff.md): the roots at zero delay.
- [Modulus of the complex exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [A phase chosen in one turn](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-argument-of-a-complex-number/a-phase-chosen-in-one-turn.md)
- [Equality of unit-circle exponentials](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)

## Sources

The bound and the positive first delay are derived here from $f_\tau$. The frequency criterion
and phase congruence use `QuadraticDelay.exists_imaginaryRoot_iff` and
`QuadraticDelay.imaginaryRoot_iff` with coefficients $(-T,D,-\beta,\beta d)$.
