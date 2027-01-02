# Regular spherical Bessel functions solve the spherical Bessel equation

Let $\ell\ge0$ be an integer, and let $j_\ell(s)=\sqrt{\pi/(2s)}\,J_{\ell+1/2}(s)$ for $s>0$ be the [regular spherical Bessel function](regular-spherical-bessel-profile-of-integer-order.md). On $(0,\infty)$ it is twice differentiable, and for every $s>0$

$$s^2j_\ell''(s)+2sj_\ell'(s)+\bigl(s^2-\ell(\ell+1)\bigr)j_\ell(s)=0.$$

The primes denote differentiation in $s$.

## Proof sketch

Put $\nu=\ell+\tfrac12$. The function $J_\nu$ solves Bessel's equation $s^2J''+sJ'+(s^2-\nu^2)J=0$ on $s>0$; the first page under "Proof depends on" states this for orders that are not integers, such as $\nu$. For $F(s)=s^{-1/2}J(s)$ differentiation gives

$$s^2F''+2sF'=s^{-1/2}\bigl(s^2J''+sJ'-\tfrac14J\bigr).$$

Hence $s^2F''+2sF'+(s^2-\nu^2+\tfrac14)F=0$, and $\nu^2-\tfrac14=\ell(\ell+1)$. The function $j_\ell$ is the constant $\sqrt{\pi/2}$ times $F$ for $J=J_\nu$.

## Expansion

- Compare the statement with (8.1.20) of the source below, at unit spectral parameter, and record where the source states it.

## Depends on

- [Regular spherical Bessel profile of integer order](regular-spherical-bessel-profile-of-integer-order.md)
- [Bessel function of the first kind](../bessel-j.md)

## Proof depends on

- [Independent Bessel solutions of opposite noninteger orders](../noninteger-order-solution-pair.md): $J_\nu$ solves Bessel's equation of order $\nu$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=284), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026; not read here), §8.1.4, p. 274, (8.1.20) at unit spectral parameter and the paragraph identifying the first- and second-kind spherical Bessel solutions.
