# Strong time derivative of the wave state

Let $H$ be a nonnegative self-adjoint operator on a nonzero separable complex Hilbert space $X$. Put $B=\sqrt H$ and give $D(B)$ the graph norm. For $f\in D(H)$, $v\in D(B)$, define

$$u(t)=\cos(tB)f+q_t(B)v,\qquad p(t)=-B\sin(tB)f+\cos(tB)v,$$

where $q_t(r)=\sin(tr)/r$ for $r>0$ and $q_t(0)=t$. For every real $t$ the state lies in $D(H)\oplus D(B)$ and

$$\frac{d}{dt}(u(t),p(t))=(p(t),-Hu(t))\qquad\text{in }D(B)\oplus X.$$

Thus the derivative of the displacement is taken in the graph norm of $B$, not only in $X$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Lower bound for a symmetric Hilbert-space operator](lower-bound-of-a-symmetric-operator.md): use the lower bound zero.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
- [Sine propagator for an abstract wave equation](../../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-evolution-by-spectral-square-roots/abstract-wave-sine-propagator.md): take $A=-H$.
- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Spectrum in the multiplication model of a nonnegative operator](spectrum-in-the-multiplication-model-of-a-nonnegative-operator.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Integrating the pointwise inner product](../../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Complex sine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Complex cosine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Sum of squares of complex sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md)
- [Complex derivative of sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Complex derivative of cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): integrate the squared differences between the difference quotients and their pointwise limits.

## Expansion

In multiplication coordinates with frequency $r=\sqrt m$, bound the three time derivatives of $u$, $ru$ and $p$ by a fixed multiple of $(1+r^2)|f|+(1+r)|v|$. Treat the zero frequency as the affine solution $f+tv$.

## Sources

Derived here from the linked results.
