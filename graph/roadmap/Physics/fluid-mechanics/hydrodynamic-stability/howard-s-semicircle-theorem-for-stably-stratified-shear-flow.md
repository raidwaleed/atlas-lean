# Howard's semicircle theorem for stably stratified shear flow

Here a normal mode of the Taylor–Goldstein problem is, by definition, a solution of the boundary-value problem below with a non-real phase speed. The problem is motivated by small two-dimensional disturbances, with stream function the real part of $\varphi(y)\,e^{ik(x-ct)}$ for a real wavenumber $k\neq0$, of an inviscid Boussinesq parallel shear flow with velocity $U(y)$ and squared buoyancy frequency $N^2(y)$ between rigid walls at $y=a$ and $y=b$. This reduction, which needs $k\neq0$, is not part of the formal statement.

Let $a<b$ and let $k$ be real; $k=0$ is allowed. Let $U:\mathbb R\to\mathbb R$ be twice continuously differentiable on $[a,b]$, let $N^2:\mathbb R\to\mathbb R$ be continuous on $[a,b]$, and let $c\in\mathbb C$ with $\operatorname{Im}c\neq0$, so that $U(y)-c\neq0$ for every real $y$. Let $\varphi:\mathbb R\to\mathbb C$ be twice continuously differentiable on $[a,b]$ and not identically zero on $[a,b]$, with $\varphi(a)=\varphi(b)=0$ and

$$
(U-c)\,(\varphi''-k^2\varphi)-U''\varphi+\frac{N^2\,\varphi}{U-c}=0\qquad\text{on }[a,b],
$$

where the derivatives are taken within $[a,b]$, so one-sided at $a$ and $b$.

Suppose that $N^2(y)\ge0$ and $m\le U(y)\le M$ for every $y\in[a,b]$. Then

$$
\Bigl(\operatorname{Re}c-\frac{m+M}{2}\Bigr)^2+(\operatorname{Im}c)^2\le\Bigl(\frac{M-m}{2}\Bigr)^2,
$$

that is, $c$ lies in the closed disc of the complex plane that has the real segment $[m,M]$ as a diameter.

## Background

- [Rayleigh's inflection-point criterion](../inviscid-flow/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)
- [Inviscid normal modes of plane Couette flow](inviscid-normal-modes-of-plane-couette-flow.md): with $N^2 = 0$ the equation above is the Rayleigh equation, written for the stream function; for the linear profile of plane Couette flow, with nonzero shear and $k > 0$, it has no smooth eigenfunction for any complex phase speed.

## Sources

- L. N. Howard, "Note on a paper of John W. Miles", *Journal of Fluid Mechanics* 10 (1961), 509–512 (not read; unverified).
