# Exact angular obstruction to two-ray harmonic recovery

Fix $R>0$ and $0 < \alpha\le\pi$. On the space of real harmonic functions on $|z| < R$, consider the sampling map

$$
u\longmapsto\bigl((u(r_k))_k,(u(s_ke^{i\alpha}))_k\bigr),
$$

where $(r_k)$ and $(s_k)$ are any two known sequences in $(0,R)$, each with distinct terms and tending to zero. The map is injective if and only if $\alpha/\pi$ is irrational. This is uniqueness from exact samples, not a stability estimate.

Let $d_n,e_n$ be the Taylor coefficients at zero of $t\mapsto u(t)$ and $t\mapsto u(te^{i\alpha})$, respectively. Then $d_0=e_0=u(0)$. For $n\ge1$ let $b_n$ be the coefficient of $t^n$ in the Taylor series at zero of $t\mapsto u(te^{i\pi/(2n)})$. Whenever $n\ge1$ and $\sin(n\alpha)\ne0$,

$$
b_n=\frac{e_n-d_n\cos(n\alpha)}{\sin(n\alpha)}.
$$

If $\alpha/\pi=p/q$ for positive coprime integers $p,q$, the kernel consists exactly of the real harmonic functions $u$ on the disk with $u(0)=0$, with $d_n=0$ for every $n\ge1$ and with $b_n=0$ for every $n\ge1$ that is not divisible by $q$. In particular, the kernel is independent of the two sequences and contains the nonzero function $z\mapsto\operatorname{Im}(z^q)$.

See [Sampled restrictions of a harmonic function to two radii](sampled-restrictions-of-a-harmonic-function-to-two-radii.md) for the expansion of $u$ with the coefficients $u(0)$, $d_n$ and $b_n$, and [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md) for harmonic functions.

## Proof sketch

By [Sampled restrictions of a harmonic function to two radii](sampled-restrictions-of-a-harmonic-function-to-two-radii.md), the function $u$ has the expansion

$$
u(re^{i\theta})=u(0)+\sum_{n\ge1}r^n\bigl(d_n\cos(n\theta)+b_n\sin(n\theta)\bigr)\qquad(0\le r < R,\ \theta\in\mathbb R).
$$

In each degree $n\ge1$ one has $e_n=d_n\cos(n\alpha)+b_n\sin(n\alpha)$, which gives $b_n$ when $\sin(n\alpha)\ne0$. The equation $\sin(n\alpha)=0$ is equivalent to $e^{in\alpha}=e^{-in\alpha}$, and by [Equality of unit-circle exponentials](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md) it holds exactly when $n\alpha/\pi$ is an integer. For $n\ge1$ this does not happen if $\alpha/\pi$ is irrational. So, for an irrational angle ratio, equality of the samples gives equal Taylor terms of every degree at the center, and [Harmonic functions with the same derivatives at a point of a connected open set coincide](harmonic-functions-with-equal-derivatives-at-a-point-coincide.md). If $\alpha/\pi=p/q$ in lowest terms, then $n\alpha/\pi$ is an integer exactly when $q$ divides $np$, that is, by [Divisibility of a product through the gcd](../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/int-dvd-mul-iff-div-gcd-dvd.md), when $q$ divides $n$. A function whose expansion has zero constant term and only sine terms of degrees divisible by $q$ vanishes along both rays. [Harmonicity of the real and imaginary parts of a holomorphic function](../harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md), applied to $z^q$, gives the nonzero kernel example.

## Sources

The disk sampling criterion, recovery formula, and kernel are derived here.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.1, (6.4.6)–(6.4.10), printed p. 227 (not read; unverified): the angular modes $\cos(n\theta)$ and $\sin(n\theta)$ only.
- L. Flatto, D. J. Newman and H. S. Shapiro, *The level curves of harmonic functions*, Trans. Amer. Math. Soc. 123 (1966), 425–436, §III.1, pp. 425–426 (not read; unverified): for entire planar harmonic functions on two lines, uniqueness at irrational multiples of $\pi$ and nonzero examples at rational angles.
