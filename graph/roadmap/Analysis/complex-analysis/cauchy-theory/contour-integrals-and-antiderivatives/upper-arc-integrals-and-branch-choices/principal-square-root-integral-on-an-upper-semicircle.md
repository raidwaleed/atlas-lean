# Principal square-root integral on an upper semicircle

Let $C$ be the upper semicircle $z=3e^{it}$, $0\le t\le\pi$, traversed from $3$ to $-3$. Use the principal square root $z^{1/2}=\sqrt r\,e^{i\theta/2}$ for $z=re^{i\theta}$ with $r>0$ and $-\pi<\theta<\pi$. Although $-3$ is on its cut, the contour integral exists and

$$
\int_C z^{1/2}\,dz=-2\sqrt3\,(1+i).
$$

At the final parameter the integrand of the real-parameter integral is taken by its left-hand limit; this does not assign a principal-branch value at $-3$.

For a smooth parametrization $z=\gamma(t)$ on $[a,b]$, the oriented contour integral of $g$ is $\int_a^b g(\gamma(t))\gamma'(t)\,dt$.

## Proof sketch

For $0\le t<\pi$ the integrand of the real-parameter integral is $3\sqrt3\,i\,e^{3it/2}$, with primitive $2\sqrt3\,e^{3it/2}$. After taking the one-sided limit at $t=\pi$, evaluate the primitive at the endpoints: $2\sqrt3\,(e^{3\pi i/2}-1)=-2\sqrt3\,(1+i)$.

## Background

- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Integrals of Functions with Branch Cuts,” Example 1](https://complex-analysis.com/content/integrals_of_functions_with_branch_cuts.html#section1), the radius-three parametrization, the one-sided endpoint calculation and the final value.
