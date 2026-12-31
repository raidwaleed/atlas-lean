# Finite remainder for the resolvent of a complex measure

Let $\mu$ be a finite complex Borel measure on $\mathbb R$ carried by $I=[-R,R]$, with $R>0$. Write $m_j=\int_I x^j\,d\mu(x)$ for integers $j\ge0$ and $F(z)=\int_I(x-z)^{-1}\,d\mu(x)$ for $|z|>R$. Then for every such $z$ and every integer $n\ge0$,

$$-z^{n+1}\left(F(z)+\sum_{j=0}^{n-1}\frac{m_j}{z^{j+1}}\right)=m_n+\int_I\frac{x^{n+1}}{z-x}\,d\mu(x).$$

The sum is empty when $n=0$. All integrands are taken to be zero off $I$.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md)
- [Total variation of a vector measure](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/variation.md)
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md)
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Continuous evaluation of a polynomial](../../../../Topology/topological-rings-fields/continuity-of-polynomial-evaluation/continuous-evaluation-of-a-polynomial.md)
- [Continuity of division-ring operations](../../../../Topology/topological-rings-fields/topological-division-rings/continuity-of-division-ring-operations.md): on $I$ the denominators are nonzero, so each kernel is continuous.
- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): extend the continuous restrictions by zero; a relatively open subset of the closed interval is Borel on the line.
- [Bounded measurable functions integrable against complex measures](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-integrable.md)
- [Finite geometric sum multiplied by one minus the ratio](../../../../Algebra/big-operators/finite-geometric-sums/finite-geometric-sum-times-one-minus-the-ratio.md): use $q=x/z$ and $n+1$ terms.
- [Pointwise equality preserves bounded complex integrals](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-congr-fun.md): the pointwise equality on the interval holds on the line after extending each summand by zero.
- [Zero function has zero complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-zero.md): the empty sum integrates to zero.
- [Additivity of the bounded complex integrand](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-add.md)
- [Complex homogeneity of the bounded integrand](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-smul.md)
- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md): apply additivity one term at a time.

## Expansion

For $x\in I$ the geometric identity reads

$$\frac{1}{z-x}=\sum_{j=0}^{n}\frac{x^j}{z^{j+1}}+\frac{x^{n+1}}{z^{n+1}(z-x)}.$$

Integrate and use $\int_I (z-x)^{-1}\,d\mu(x)=-F(z)$. Move just the terms with $j<n$ to the left and multiply by $z^{n+1}$. In particular for $n=0$ the left side is $-zF(z)$, not $zF(z)$.

## Sources

- The argument is derived here.
