# Comparison principle for the $p$-Laplacian

Let $n \ge 1$, let $\Omega \subset \mathbb R^n$ be a bounded open set and $1 < p < \infty$, and read $|\xi|^{p-2} \xi$ as $0$ for $\xi = 0$. Let $u, v \in W^{1,p}(\Omega)$ be real functions such that $(u - v)^+ = \max(u - v, 0)$ belongs to [$W^{1,p}_0(\Omega)$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md) and

$$
\int_\Omega |\nabla u|^{p-2} \nabla u \cdot \nabla \varphi \, dx \le \int_\Omega |\nabla v|^{p-2} \nabla v \cdot \nabla \varphi \, dx
$$

for every $\varphi \in W^{1,p}_0(\Omega)$ with $\varphi \ge 0$ almost everywhere. Then $u \le v$ almost everywhere in $\Omega$.

In particular, let $f$ be a continuous linear functional on $W^{1,p}_0(\Omega)$. If, for all these $\varphi$, the left-hand integral is at most $\langle f, \varphi \rangle$ and the right-hand integral is at least $\langle f, \varphi \rangle$, that is, if $u$ is a weak subsolution and $v$ a weak supersolution of $-\operatorname{div}(|\nabla w|^{p-2} \nabla w) = f$, and if $(u - v)^+ \in W^{1,p}_0(\Omega)$, then $u \le v$ almost everywhere in $\Omega$.

## Expansion

Put $V(\xi) = |\xi|^{p-2} \xi$. For $\xi, \eta \in \mathbb R^n$ the Cauchy–Schwarz inequality gives

$$
(V(\xi) - V(\eta)) \cdot (\xi - \eta) \ge |\xi|^p + |\eta|^p - |\xi|^{p-1} |\eta| - |\eta|^{p-1} |\xi| = (|\xi|^{p-1} - |\eta|^{p-1}) (|\xi| - |\eta|) \ge 0 .
$$

If the left-hand side is $0$, then $|\xi| = |\eta|$ and $\xi \cdot \eta = |\xi| \, |\eta|$, so $|\xi - \eta|^2 = 0$ and $\xi = \eta$.

By Hölder's inequality the integrals in the hypothesis are finite, since $|V(\nabla u)| = |\nabla u|^{p-1}$ is in $L^{p/(p-1)}(\Omega)$. Take $\varphi = (u - v)^+$. Its weak gradient is $\nabla u - \nabla v$ on $\{u > v\}$ and $0$ elsewhere, so the hypothesis reads

$$
\int_{\{u > v\}} (V(\nabla u) - V(\nabla v)) \cdot (\nabla u - \nabla v) \, dx \le 0 .
$$

The integrand is nonnegative, so it is $0$ almost everywhere on $\{u > v\}$, and there $\nabla u = \nabla v$ almost everywhere. Hence $\nabla \varphi = 0$ almost everywhere in $\Omega$, and Poincaré's inequality on $W^{1,p}_0(\Omega)$ gives $\varphi = 0$, that is, $u \le v$ almost everywhere. This is the proof, and it is not part of the statement.

- Source-check: look in Lindqvist's book for the comparison principle, compare the statement with it and give the place.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Weak gradients of the positive and negative parts](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-the-positive-and-negative-parts.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)

## Sources

- P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation*, SpringerBriefs in Mathematics, Springer, 2019, [doi:10.1007/978-3-030-14501-9](https://doi.org/10.1007/978-3-030-14501-9) (not read; unverified).
