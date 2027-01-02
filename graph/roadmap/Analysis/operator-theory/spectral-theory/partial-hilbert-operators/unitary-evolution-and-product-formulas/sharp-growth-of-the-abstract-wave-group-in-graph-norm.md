# Sharp growth of the abstract wave group in the graph norm

Let $H$ be a nonnegative self-adjoint operator on a nonzero separable complex Hilbert space $X$, let $\sqrt H$ be its nonnegative self-adjoint square root, and put $E=D(\sqrt H)\oplus X$. Functions of $H$ are defined by spectral integration against its projection-valued measure; the quotient $\sin(t\sqrt\lambda)/\sqrt\lambda$ is assigned its continuous value $t$ at $\lambda=0$. For real $t$, define $V(t)$ on $E$ by

$$
V(t)(f,v)=\Big(\cos(t\sqrt H)f+\frac{\sin(t\sqrt H)}{\sqrt H}v,\ -\sqrt H\sin(t\sqrt H)f+\cos(t\sqrt H)v\Big).
$$

For data $(f,v)\in D(H)\oplus D(\sqrt H)$, the first component $u(t)$ of $V(t)(f,v)$ solves $u^{\prime\prime}+Hu=0$ with $u(0)=f$ and $u'(0)=v$, and the second component is $u'(t)$. Give $E$ the inhomogeneous graph norm

$$
\|(f,v)\|_E^2=\|f\|^2+\|\sqrt H f\|^2+\|v\|^2.
$$

For every real $t$ the operator norm satisfies

$$
\|V(t)\|_{E\to E}\le \frac{\sqrt{4+t^2}+|t|}{2}.
$$

If $0\in\sigma(H)$, equality holds at every $t$, whether or not $H$ has a zero eigenvector. If instead $\delta=\inf\sigma(H)>0$, put $d=1/\sqrt{\delta(1+\delta)}$. Then $\|V(t)\|_{E\to E}\le(\sqrt{4+d^2}+d)/2$ for all $t$. Thus this group is uniformly bounded in the graph norm exactly when the spectrum is separated from zero.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Lower bound for a symmetric Hilbert-space operator](lower-bound-of-a-symmetric-operator.md): use the lower bound zero.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectrum of an operator with a domain](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Eigenvalues of an operator with a domain](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/eigenvalues-of-an-operator-with-a-domain.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Sine propagator for an abstract wave equation](../../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-evolution-by-spectral-square-roots/abstract-wave-sine-propagator.md): take $A=-H$.
- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)
- [Spectrum in the multiplication model of a nonnegative operator](spectrum-in-the-multiplication-model-of-a-nonnegative-operator.md)
- [Norm of a continuous two-by-two multiplier on a spectral set](norm-of-a-continuous-two-by-two-multiplier-on-a-spectral-set.md)
- [Norm of a single wave mode in graph coordinates](norm-of-a-single-wave-mode-in-graph-coordinates.md)
- [Strong time derivative of the wave state](strong-time-derivative-of-the-wave-state.md)
- [Limit of the sine quotient at zero](../../../../inequalities/hilbert-s-inequality/sine-quotient-limit-at-zero.md): continuity of $q$ at $\lambda=0$ for fixed $t$ (with $t=0$ immediate).
- [Complex sine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Complex cosine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Sum of squares of complex sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md)
- [Sine of a complex sum](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sine-of-a-complex-sum.md)
- [Cosine of a complex sum](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-sum.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for continuity of the state on each vector, using the local uniform bound on the matrices.
- [Integrating the pointwise inner product](../../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)

## Expansion

Identify the graph space isometrically with two copies of $L^2$ by multiplying the displacement by $\sqrt{1+m}$. Apply the single-mode norm formula and test every point of the spectrum by localization. In the gapless case do not assume an eigenvector at zero. Check the strong derivative on the smaller data domain separately.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, printed pp. 148–149: the abstract wave equation, its first-order form (5.9) and the propagator (5.10), with data in $D(H)\oplus D(\sqrt H)$ as in Problem 5.3; see also (5.8).

The main result is derived here.
