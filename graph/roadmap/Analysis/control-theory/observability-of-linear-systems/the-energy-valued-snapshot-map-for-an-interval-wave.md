# The energy-valued snapshot map for an interval wave

Let $c,L,T>0$ and take $L^2(0,L)$ with Lebesgue measure, over the reals or
complex numbers. For $n\ge 1$ write $f_n$ for the coefficient of $f$ in the
orthonormal sine basis with

$$
e_n(x)=\sqrt{2/L}\sin(n\pi x/L),\qquad \omega_n=c\pi n/L.
$$

For a finite linear combination $h$ of these modes, consider the wave equation
$u_{tt}=c^2u_{xx}$ on $0\lt x\lt L$, $t>0$, with $u(0,t)=u(L,t)=0$ and initial data
$u(x,0)=0$, $u_t(x,0)=h(x)$. Here $h$ denotes its finite sine sum. There is a
unique solution of class $C^2$ on $[0,L]\times[0,\infty)$, with derivatives
continuous up to the boundary. Its coefficients are

$$
u_n(t)=h_n\frac{\sin(\omega_n t)}{\omega_n},\qquad t\ge 0.
$$

Let $Y$ consist of the displacements $y\in L^2(0,L)$ for which

$$
\|y\|_Y^2=\sum_{n\ge 1}\omega_n^2|y_n|^2<\infty.
$$

The snapshot $h\mapsto u(\cdot,T)$ extends uniquely to a bounded linear map
$S_T:L^2(0,L)\to Y$ of norm at most one. For every $h\in L^2(0,L)$,

$$
(S_Th)_n=h_n\frac{\sin(\omega_n T)}{\omega_n}.
$$

Viewed in $L^2(0,L)$, this is also the continuous extension in the ordinary
$L^2$ norm. No point values of a general initial velocity are required.

## Depends on

- [Fixed-end string problem](../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/fixed-end-string-problem.md): take zero displacement and treat complex data componentwise.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The sine Hilbert basis of $L^2([0,1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bounded linear operators and their norms](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Normal modes of a string with fixed ends](../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md): finite superposition in part 2.
- [Derivative of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-deriv.md)
- [Second derivative of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- [Symmetry of mixed partial derivatives](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Expansion in a Hilbert basis](../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md)
- [Parseval's identity for a Hilbert basis](../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [Absolute bound for the real sine](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/sine-absolute-bound.md)

## Expansion

Separate classical uniqueness for finite sine data from convergence of the
snapshots in the weighted norm.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=137), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §4.1, (4.1.1)–(4.1.3), printed p. 127 (not read; unverified), for the interval problem and initial data, and Proposition 4.1.1, (4.1.9)–(4.1.10), printed p. 129 (not read; unverified), for the sine modes. The snapshot result is derived here.
