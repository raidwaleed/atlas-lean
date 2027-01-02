# Squire's theorem for viscous parallel shear flows

A normal mode of a viscous parallel shear flow between two no-slip walls, if its complex phase speed has nonnegative imaginary part (in particular a growing mode), gives a two-dimensional normal mode with the same phase speed and the same wall-normal velocity at a Reynolds number that is at most the original one, and strictly smaller when the spanwise wavenumber is nonzero.

Here a normal mode is, by definition, a solution of the boundary value problem below. The problem comes from the incompressible Navier–Stokes equations in dimensionless form, linearised about the parallel flow with velocity $U(y)$ in the $x$ direction, for a disturbance whose velocity components in the $x$, $y$, $z$ directions and pressure are $u(y)$, $v(y)$, $w(y)$ and $p(y)$ times $e^{i(\alpha x + \beta z - \alpha c t)}$; as $\alpha > 0$, this factor grows in time exactly when $\operatorname{Im} c > 0$. This derivation is not part of the formal statement.

Let $a < b$, let $\alpha > 0$ and $\beta$ be real wavenumbers, let $\mathrm{Re} > 0$ be the Reynolds number and let $c \in \mathbb{C}$ be the phase speed. Let $U : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$. All derivatives are taken within $[a, b]$, so they are one-sided at $a$ and $b$. Call a quadruple $(u, v, w, p)$ of functions $\mathbb{R} \to \mathbb{C}$ a normal mode on $[a, b]$ for the profile $U$, with wavenumbers $(\alpha, \beta)$, Reynolds number $\mathrm{Re}$ and phase speed $c$, if $u$, $v$, $w$ are twice continuously differentiable on $[a, b]$, $p$ is continuously differentiable on $[a, b]$, and for every $y \in [a, b]$

$$i\alpha(U - c)\,u + U'\,v = -i\alpha\,p + \frac{u'' - (\alpha^2 + \beta^2)\,u}{\mathrm{Re}},$$

$$i\alpha(U - c)\,v = -p' + \frac{v'' - (\alpha^2 + \beta^2)\,v}{\mathrm{Re}},$$

$$i\alpha(U - c)\,w = -i\beta\,p + \frac{w'' - (\alpha^2 + \beta^2)\,w}{\mathrm{Re}},$$

$$i\alpha\,u + v' + i\beta\,w = 0,$$

if $u = v = w = 0$ at $y = a$ and at $y = b$, and if $u$, $v$, $w$, $p$ are not all identically zero on $[a, b]$.

Let $(u, v, w, p)$ be such a normal mode with $\operatorname{Im} c \ge 0$, and put $\kappa = \sqrt{\alpha^2 + \beta^2}$. Then

$$\left(\frac{\alpha u + \beta w}{\kappa},\ v,\ 0,\ \frac{\kappa\, p}{\alpha}\right)$$

is a normal mode on $[a, b]$ for the same profile $U$ and the same phase speed $c$, with wavenumbers $(\kappa, 0)$ and Reynolds number $\alpha\,\mathrm{Re}/\kappa$, both $\kappa$ and $\alpha\,\mathrm{Re}/\kappa$ being positive; in particular its four components are not all identically zero on $[a, b]$. Moreover $\alpha\,\mathrm{Re}/\kappa \le \mathrm{Re}$, and $\alpha\,\mathrm{Re}/\kappa < \mathrm{Re}$ when $\beta \ne 0$.

## Background

- [Squire's theorem for inviscid parallel shear flows](../squire-s-theorem-for-inviscid-parallel-shear-flows.md) is the analogue for an ideal incompressible fluid in a channel with impermeable walls: there an oblique normal-mode solution with streamwise and spanwise wavenumbers $k_x > 0$ and $k_y > 0$ is mapped to a two-dimensional solution with the same vertical velocity, with the frequency rescaled. The wall-normal coordinate is $z$ there and $y$ here.

## Sources

- H. B. Squire, "On the stability for three-dimensional disturbances of viscous fluid flow between parallel walls", *Proceedings of the Royal Society of London A*, 1933 (not read; unverified).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, Cambridge University Press, 1981 (not read; unverified).
