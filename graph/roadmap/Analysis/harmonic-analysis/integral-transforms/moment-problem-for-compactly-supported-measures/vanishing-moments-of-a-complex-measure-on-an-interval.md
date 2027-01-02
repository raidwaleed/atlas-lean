# Vanishing moments of a complex measure on an interval

Let $\mu$ be a finite complex Borel measure on $\mathbb R$ with $|\mu|(\mathbb R\setminus I)=0$ for $I=[-R,R]$, $R>0$. If

$$\int_I x^j\,d\mu(x)=0\qquad(j=0,1,2,\ldots),$$

then $\mu=0$. Here the integrand on the line is $x^j$ on $I$ and zero outside.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md)
- [Total variation of a vector measure](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/variation.md)
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md)
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)

## Proof depends on

- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md): each positive or negative part is obtained by testing a signed measure on a subset from the Hahn decomposition.
- [Real-part variation bounded by complex variation](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/variation-re-le.md)
- [Imaginary-part variation bounded by complex variation](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/variation-im-le.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): every Borel subset of the complement has zero variation for each coordinate.
- [Continuous evaluation of a polynomial](../../../../Topology/topological-rings-fields/continuity-of-polynomial-evaluation/continuous-evaluation-of-a-polynomial.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): $x^j$ is Borel and the interval is closed.
- [Pasting two measurable maps on a measurable set](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md): paste the monomial and zero on the interval and its complement.
- [Integrability on a finite-measure set from an almost everywhere bound](../../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md): the truncated real monomial is bounded by $R^j$ on the line and the four positive measures are finite.
- [The complex integral through the Jordan parts of the real and imaginary parts](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-through-jordan-parts.md): the integrals of a real test read off the two signed coordinates separately.
- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): $a\mapsto a+0i$ is a real-linear isometry.
- [Passing a continuous linear map through a Bochner integral](../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): pass the real inclusion into $\mathbb C$ through each positive-measure integral.
- [Bochner integral under almost everywhere equality](../../real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md): under each Jordan part the truncated test equals the full real monomial almost everywhere.
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): apply to the positive and negative parts of each coordinate, not directly to the complex measure.

## Expansion

Write $s=\operatorname{Re}\mu$ and $t=\operatorname{Im}\mu$. For $v=s,t$ and Borel $E\subseteq I^c$, the one-piece partition gives $|v(E)|\le |v|(E)=0$. In particular the Hahn formulas give $v^+(I^c)=v^-(I^c)=0$; knowing just $v(I^c)=0$ would not suffice.

The real and imaginary parts of each zero moment now give, respectively for $v=s$ and $v=t$,

$$\int_{\mathbb R} x^j\,dv^+(x)=\int_{\mathbb R} x^j\,dv^-(x).$$

This includes equality of total masses at $j=0$. Compact moment determinacy gives $s^+=s^-$ and $t^+=t^-$, so both coordinates vanish on every Borel set.

## Sources

- The argument is derived here.
