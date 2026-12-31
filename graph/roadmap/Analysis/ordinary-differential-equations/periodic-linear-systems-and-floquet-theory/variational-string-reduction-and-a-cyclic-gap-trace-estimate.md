# Variational string reduction and a cyclic-gap trace estimate

Let $L>0$ and let $p,\rho$ be positive measurable real functions of period $L$, bounded above and bounded away from zero. Fix a total phase $\theta\in[-\pi,\pi]$ across the cell and put $q=e^{i\theta}$. On an interval $(0,b)$ write $H^1_\theta(0,b)$ for the complex functions whose real and imaginary parts belong to $H^1((0,b))$ and whose continuous representatives satisfy $u(b)=q u(0)$.

An equivalent description uses the absolutely continuous representatives on $[0,b]$ with square-integrable derivative and the same endpoint condition.

A cell eigenfunction at $\lambda$ is a nonzero absolutely continuous displacement $u$ on $[0,L]$ with an absolutely continuous flux $F$ such that $F=pu'$ and $-F'=\lambda\rho u$ almost everywhere, and

$$
(u(L),F(L))=q(u(0),F(0)).
$$

Put $A=\int_0^L p(x)^{-1}\,dx$, $M=\int_0^L\rho(x)\,dx$. Use the resistance coordinate $s$ and its inverse $x(s)$ to define

$$
s(x)=\frac1A\int_0^x p(v)^{-1}\,dv,\qquad
m(s)=\frac A M p(x(s))\rho(x(s)).
$$

Then $\int_0^1 m(s)\,ds=1$. The lowest cell eigenvalue $\lambda_1(\theta)$ exists, and

$$
AM\lambda_1(\theta)
=AM\min_{0\ne u\in H^1_\theta(0,L)}
\frac{\int_0^L p|u'|^2\,dx}{\int_0^L\rho|u|^2\,dx}
=\min_{0\ne y\in H^1_\theta(0,1)}
\frac{\int_0^1|y'|^2\,ds}{\int_0^1 m|y|^2\,ds}.
$$

The substitution $y(s)=u(x(s))$ identifies the minimizers. Every minimizer gives a cell eigenfunction. For $z=AM\lambda$, the eigenfunction equation becomes

$$
y'=w,\qquad -w'=zmy,\qquad (y(1),w(1))=q(y(0),w(0)),
$$

with $w(s)=A F(x(s))$. Both components are absolutely continuous and the equations hold almost everywhere.

For real $z$, let $T(z)$ send the initial data $(y(0),w(0))$ of this differential system to the data at $1$, without imposing the endpoint condition. Then $\det T(z)=1$ and the full trace satisfies

$$
\operatorname{tr}T(AM\lambda_1(\theta))=2\cos\theta.
$$

For $k\ge1$, integrate over $0 < s_1 < \cdots < s_k < 1$ with $s_{k+1}=1+s_1$. The trace has the absolutely convergent expansion

$$
\operatorname{tr}T(z)=2+\sum_{k=1}^{\infty}(-z)^k c_k,\qquad
c_k=\int_{0 < s_1 < \cdots < s_k < 1}\prod_{j=1}^k\bigl[(s_{j+1}-s_j)m(s_j)\bigr]\,ds_1\cdots ds_k.
$$

Here $c_1=1$ and $0\le c_k\le 1/(k!\,k^k)$. Put

$$
G(s)=\int_0^s(m(v)-1)\,dv,\qquad \bar G=\int_0^1G(s)\,ds,\qquad
V=\int_0^1|G(s)-\bar G|^2\,ds.
$$

With $d=|s-t|$ the second coefficient is

$$
c_2=\frac12\int_0^1\int_0^1 d(1-d)m(s)m(t)\,ds\,dt=\frac1{12}-V.
$$

For $|z|\le1$,

$$
\left|\operatorname{tr}T(z)-\left(2-z+\left(\frac1{12}-V\right)z^2\right)\right|
\le \frac{|z|^3}{100}.
$$

## Depends on

- [Sobolev space $H^1(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Sturm–Liouville expression with locally integrable coefficients](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/sturm-liouville-expression-with-locally-integrable-coefficients.md)

## Proof depends on

- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md)
- [Interval Sobolev membership from a locally absolutely continuous representative](../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/interval-sobolev-membership-from-a-locally-absolutely-continuous-representative.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Weak subsequence extraction in $W^{1,p}$](../../../MeasureTheory/lp-spaces/weak-convergence-in-lp-spaces/weak-limits-of-sobolev-gradients-and-majorants/weak-subsequence-extraction-in-w1p.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
- [Integration by parts for complex absolutely continuous functions](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/integration-by-parts-for-complex-absolutely-continuous-functions.md)
- [Inhomogeneous Sturm–Liouville initial-value problem](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/sturm-liouville-inhomogeneous-ivp.md)
- [Constancy of the modified Sturm–Liouville Wronskian](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/constant-sturm-liouville-wronskian.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Weighted AM–GM inequality](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)

## Related topics

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md)

## Sources

The variational reduction and trace estimates are derived here. The following reference is for the string equation and boundary conventions only.

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §1.4.1, Example 1.4.1, (1.4.1), printed p. 15, for constant tension and density, and §4.2.1, Example 4.2.5, printed pp. 134–135, for quasiperiodic cell conditions (not read; unverified).
