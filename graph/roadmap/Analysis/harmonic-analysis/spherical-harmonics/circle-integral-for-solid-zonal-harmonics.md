# Circle integral for solid zonal harmonics

Let $P_n$ be the [Legendre polynomial](../../operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md) of degree $n\ge0$. Let $w,e_1,e_2$ be an orthonormal basis of $\mathbb R^3$ and put $\zeta_\phi=w+i(\cos\phi\,e_1+\sin\phi\,e_2)\in\mathbb C^3$. Write $x\cdot y$ for the bilinear extension of the scalar product to $\mathbb C^3$. Then

$$
H_n(y)=\frac1{2\pi}\int_0^{2\pi}(y\cdot\zeta_\phi)^n\,d\phi\qquad(y\in\mathbb R^3)
$$

is a real harmonic homogeneous polynomial of degree $n$, and

$$
H_n(y)=|y|^n\,P_n\Bigl(w\cdot\frac{y}{|y|}\Bigr)\qquad(y\ne0).
$$

It is the *solid zonal harmonic* of degree $n$ with axis $w$. Moreover:

1. $|P_n(z)|\le1$ for $-1\le z\le1$, and $P_n(1)=1$.
2. For $q\in\mathbb R^3$ the derivative of $H_n$ in the direction $q$ satisfies $|q\cdot\nabla H_n(y)|\le n\,|q|\,|y|^{n-1}$ if $n\ge1$.
3. Let $y=au$ with $a>0$ and $|u|=1$. With $z=u\cdot w$, $q_r=q\cdot u$ and $q_\perp=q-q_ru$, for $n\ge1$,

    $$
    q\cdot\nabla H_n(au)=a^{n-1}\bigl(n\,q_r\,P_n(z)+(q_\perp\cdot w)\,P_n'(z)\bigr).
    $$

## Depends on

- [Associated Legendre functions on the interval](../../operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md), for the Legendre polynomial $P_n$ of order zero

## Proof depends on

- [Integral of a Fourier character](../fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md), on the circle of length $2\pi$ with the measure $d\phi/(2\pi)$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
