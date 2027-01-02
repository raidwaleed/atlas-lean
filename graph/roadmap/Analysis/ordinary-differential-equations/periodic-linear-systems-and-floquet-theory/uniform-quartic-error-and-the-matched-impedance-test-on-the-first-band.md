# Uniform quartic error and the matched impedance test on the first band

Let $p,\rho$ be positive measurable real functions of period $L>0$, bounded above and bounded away from zero. Let $\theta\in[-\pi,\pi]$ be the total phase across one period, not the phase per unit length. Write $\lambda_1(\theta)$ for the lowest cell eigenvalue of

$$
-(pu')'=\lambda\rho u,\qquad
(u(L),F(L))=e^{i\theta}(u(0),F(0)).
$$

Here the complex displacement $u$ is nonzero and absolutely continuous on $[0,L]$. The flux $F$ is the absolutely continuous representative of $pu'$, with $F'=-\lambda\rho u$ almost everywhere. Equivalently, $\lambda_1(\theta)$ is the minimum of $\int_0^L p|u'|^2\,dx/\int_0^L\rho|u|^2\,dx$ over nonzero complex $H^1((0,L))$ functions satisfying just the displacement condition, using continuous representatives for both real and imaginary parts.

Set $A=\int_0^L p(x)^{-1}\,dx$, $M=\int_0^L\rho(x)\,dx$, and $z(\theta)=AM\lambda_1(\theta)$. Let $x(s)$ be the inverse of $s(x)=A^{-1}\int_0^x p(v)^{-1}\,dv$ and put

$$
m(s)=\frac A M p(x(s))\rho(x(s)),\qquad G(s)=\int_0^s(m(v)-1)\,dv,
\qquad V=\int_0^1\left|G(s)-\int_0^1 G(v)\,dv\right|^2 ds.
$$

For every $|\theta|\le1$,

$$
\left|z(\theta)-\theta^2+V\theta^4\right|\le 2|\theta|^6.
$$

The quartic coefficient $-V$ is nonpositive. It vanishes exactly when the impedance $\sqrt{p\rho}$ is matched, meaning that $p\rho$ is constant almost everywhere.

At every phase $0<|\theta|\le\pi$,

$$
0 < z(\theta)\le\theta^2,
$$

with equality in the upper bound at that phase if and only if the impedance is matched. At $\theta=\pm\pi$ the matched string has two independent lowest modes. At zero phase, $z(0)=0$ for every such string.

## Depends on

- [Sobolev space $H^1(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Sturm–Liouville expression with locally integrable coefficients](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/sturm-liouville-expression-with-locally-integrable-coefficients.md)

## Proof depends on

- [Variational string reduction and a cyclic-gap trace estimate](variational-string-reduction-and-a-cyclic-gap-trace-estimate.md)
- [Integration by parts for complex absolutely continuous functions](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/integration-by-parts-for-complex-absolutely-continuous-functions.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)
- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

The quartic estimate and the impedance criterion are derived here. The following reference is for the string equation and boundary conventions only.

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §1.4.1, Example 1.4.1, (1.4.1), printed p. 15, for constant tension and density, and §4.2.1, Example 4.2.5, printed pp. 134–135, for quasiperiodic cell conditions (not read; unverified).
