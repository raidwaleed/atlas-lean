# Adhesion velocity equals averaged gradient almost everywhere away from the boundary

This page asks how the nonlocal adhesion velocity of a function on an open set relates to the gradient of that function. It looks at points whose sensing ball stays inside the set.

Let $\Omega\subset\mathbb R^n$ be an open set with $\Omega\ne\mathbb R^n$, let $r>0$, let $B_r$ be the open ball of radius $r$ about $0$ and $|B_r|$ its Lebesgue measure, $\Omega_r=\{x\in\Omega:\operatorname{dist}(x,\partial\Omega)>r\}$, and let $F_r$ be a continuous real function on $[0,r]$. Let $W^{1,1}(\Omega)$ be the Sobolev space of integrable functions on $\Omega$ with integrable weak first derivatives, and let $\nabla u$ be the weak gradient of $u$. Extending functions by zero outside $\Omega$, the adhesion velocity of $u$ is

$$\mathcal A_ru(x)=\frac{1}{r\,|B_r|}\int_{B_r}u(x+\xi)\,F_r(|\xi|)\,\frac{\xi}{|\xi|}\,d\xi,$$

and the averaging operator on vector fields $w$ is

$$\mathcal T_rw(x)=\frac{1}{r\,|B_r|}\int_0^1\!\!\int_{B_r}F_r(|\xi|)\,\frac{\xi}{|\xi|}\big(\xi\cdot w(x+s\xi)\big)\,d\xi\,ds .$$

**Lemma.** In this setting, for $u\in W^{1,1}(\Omega)$, $\mathcal A_ru=\mathcal T_r(\nabla u)$ almost everywhere in $\Omega_r$.

## Remarks

The source's claims beyond the statement above. In the source $\Omega$ is a bounded smooth domain, $F_r(\rho)$ is continuous and positive as a function of $(r,\rho)\in[0,r_0]^2$ with $F_0(0)=n+1$, and $r\in(0,r_0]$.

Near the boundary the two sides can differ: in a one-dimensional example the adhesion velocity, extended into the boundary layer $\Omega\setminus\Omega_r$, converges in measure but not in $L^p$ (Section 3, Example 3.3).

## Proof sketch

The field $F_r(|\xi|)\,\xi/|\xi|$ is odd in $\xi$, so its integral over $B_r$ is $0$. Hence $u(x+\xi)$ can be replaced by $u(x+\xi)-u(x)$ in $\mathcal A_ru(x)$. For $x\in\Omega_r$ and $\xi\in B_r$ the segment from $x$ to $x+\xi$ lies in $\Omega$, and for almost all such $x$ and $\xi$

$$u(x+\xi)-u(x)=\int_0^1\xi\cdot\nabla u(x+s\xi)\,ds .$$

To see this for a fixed $\xi$, integrate both sides against a smooth function with compact support in $\Omega_r$, move the translations onto that function, and use the definition of the weak gradient and the fundamental theorem of calculus. Insert the formula and exchange the two integrals.

## Sources

- M. Eckardt, K. J. Painter, C. Surulescu, A. Zhigun, "Nonlocal and local models for taxis in cell migration: a rigorous limit procedure", J. Math. Biol. 81 (2020), Section 1, Eq. (1.2) (adhesion velocity), Section 3, Lemma 3.1 and Example 3.3, <https://doi.org/10.1007/s00285-020-01536-4>, PMCID PMC7716906.
