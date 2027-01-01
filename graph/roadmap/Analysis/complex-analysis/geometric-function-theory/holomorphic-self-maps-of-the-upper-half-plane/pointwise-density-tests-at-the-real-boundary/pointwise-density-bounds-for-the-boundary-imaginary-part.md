# Pointwise density bounds for the boundary imaginary part

For a Herglotz function $F$ with representing measure $\mu$, at every $x\in\mathbb R$ one has the extended-real inequalities

$$\underline D\mu(x)\ \le\ \liminf_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi}\ \le\ \limsup_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi}\ \le\ \overline D\mu(x).$$

Thus wherever the symmetric density exists, the vertical boundary value of the imaginary part divided by $\pi$ equals that density. Only the weighted mass of $\mu$ is assumed finite, not its total mass.

The same inequalities hold at every $x\in\mathbb R$ if $\mu$ is any finite nonnegative Borel measure on $\mathbb R$, including the zero measure, and $F$ is its Borel transform

$$F(z)=\int_{\mathbb R}\frac{1}{t-z}\,d\mu(t),\qquad \operatorname{Im}z>0.$$

Here $\underline D\mu(x)$ and $\overline D\mu(x)$ are again the lower and upper limits of $\mu((x-r,x+r))/(2r)$ as $r\downarrow0$. For $\mu=0$ the transform is identically zero, and all four terms are $0$.

## Depends on

- [Symmetric interval densities for a Herglotz measure](symmetric-interval-densities-for-a-herglotz-measure.md)

## Proof depends on

- [Poisson mass bounds from centered interval masses](poisson-mass-bounds-from-centered-interval-masses.md): by (3.96), $\operatorname{Im}F(x+iy)=by+\int K_y(t-x)\,d\mu(t)$. Use each local mass bound separately; $2\arctan(\delta/y)\to\pi$ for fixed $\delta>0$. Approximate the lower density from below and a finite upper density from above. If the lower density is infinite, use arbitrary finite lower bounds; if the upper density is infinite, the upper inequality is automatic.
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): on $|t-x|\ge\delta$, $K_y(t-x)\le y[2+(1+2x^2)/\delta^2]/(1+t^2)$, since $t^2\le2(t-x)^2+2x^2$. The weighted mass is finite, so the tail tends to zero with $y$; so does $by$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed., §3.4](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=137), Theorem 3.20, (3.94)–(3.96), p. 121; Theorems 3.26–3.27, (3.109)–(3.111), pp. 125–126. The local arctangent estimates are printed on p. 126. For measures of infinite total mass the weighted tail estimate above supplies the step not justified by the total-mass bound on p. 125. For the Borel transform of a finite measure: §3.2, (3.62), p. 112.
