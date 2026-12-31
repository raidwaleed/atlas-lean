# Moving-edge weak formulation for the quadratic similarity cap

For $x\in\mathbb R$ and $t>0$, write $\xi=xt^{-1/3}$ and $u(x,t)=t^{-1/3}F(\xi)$,
where $F:\mathbb R\to\mathbb R$. On any nonempty open interval $I$ on which $F$ is
$C^2$, the equation $u_t=(u u_x)_x$ holds classically wherever $\xi\in I$ if and
only if

$$
F(\xi)F'(\xi)+\tfrac13\xi F(\xi)
$$

is constant on $I$. This criterion requires no sign condition on $F$.

Suppose now that $F$ is continuous on the line, positive on a bounded interval
$(a,b)$ with $a<b$, zero elsewhere and $C^2$ on $(a,b)$. Suppose that $FF'$ tends
to zero at both endpoints from within the interval. Then $u$ solves the forward
equation classically on its positive set if and only if, for some $R>0$,

$$
a=-R,\qquad b=R,\qquad F(\xi)=\tfrac16(R^2-\xi^2)_+.
$$

Here $s_+=\max(s,0)$. For every $R>0$ this cap gives a continuous weak solution on
$\mathbb R\times(0,\infty)$. At each $t>0$ its support is $[-Rt^{1/3},Rt^{1/3}]$
and its mass $\int_{\mathbb R}u(x,t)\,dx$ is $2R^3/9$. The spatial derivative
does not exist at either moving endpoint, so the solution is not classical there.
Off the two curves the flux is $u u_x=-xu/(3t)$ and extends continuously by zero
at the edges. The weak equation is

$$
\int_0^\infty\int_{\mathbb R}
  (u\varphi_t-u u_x\varphi_x)\,dx\,dt=0
$$

for every smooth $\varphi$ compactly supported in $\mathbb R\times(0,\infty)$.

## Depends on

- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Real-line integral under scalar dilation](../../../../../MeasureTheory/haar-measure/real-line-integral-under-scalar-dilation.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Separate the first integral on an open interval from the classification with two
zero-flux endpoints. For the weak formulation, distinguish the continuous flux
from the one-sided spatial derivatives at the moving edges.

## Related topics

- [Weak moving interfaces and initial measures of the finite-mass power-law family](weak-moving-interfaces-and-initial-measures-of-the-finite-mass-power-law-family.md) gives the forward example with $m=1$ and $C=R^2/6$.

## Sources

The criterion, classification, mass and moving-edge assertions are derived here.
The equation uses the exponent $m=1$ in the power-law convention and the time
scale of $u_t=\tfrac12(u^2)_{xx}$.

- For the forward equation: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Chapter 3, Problems 11 and 15, printed pp. 124–125 (not read; unverified).
- For the Barenblatt profile and weak formulation: J. L. Vázquez, *The mathematical theories of diffusion: nonlinear and fractional diffusion*, Lecture Notes in Math. 2186 (2017), 205–278, §4.4, (4.6), and §4.5, pp. 25–26 of arXiv:1706.08241v1 (not read; unverified).
