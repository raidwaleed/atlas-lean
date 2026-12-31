# Changing the carrying interval in a complex integral

Let $\mu$ be a finite complex Borel measure on $\mathbb R$. Suppose $I=[-R,R]$ and $J=[-S,S]$ with $R,S>0$ both carry $\mu$, meaning that $|\mu|(I^c)=|\mu|(J^c)=0$. If $f:I\cup J\to\mathbb C$ is continuous, then

$$\int_I f\,d\mu=\int_J f\,d\mu,$$

where each integrand is extended by zero off its interval. In particular all moments agree, as do the integrals of $(x-z)^{-1}$ for every $|z|>\max(R,S)$.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md)
- [Total variation of a vector measure](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/variation.md)
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md)
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): each closed bounded real interval is compact.
- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): the restrictions, hence also their zero extensions, are bounded.
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): use the Borel structures on the two intervals.
- [Total-variation almost-everywhere equality preserves complex integrals](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-congr-ae.md): compare the bounded extensions on the smaller carrying interval.
- [Continuous evaluation of a polynomial](../../../../Topology/topological-rings-fields/continuity-of-polynomial-evaluation/continuous-evaluation-of-a-polynomial.md): use the monomial $x^j$ for each integer $j\ge0$.
- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): the real inclusion in $\mathbb C$ preserves distances.
- [Continuity of division-ring operations](../../../../Topology/topological-rings-fields/topological-division-rings/continuity-of-division-ring-operations.md): for the resolvent, $x-z$ never vanishes on either interval.

## Expansion

For an open set $G\subseteq\mathbb C$, the preimage under the extension from $I$ is a relatively open subset of $I$, together with $I^c$ if $0\in G$. It is Borel in $\mathbb R$ because $I$ is closed. The same holds for $J$. The two centered intervals are nested, so their intersection is one of them and has null complement for total variation. On that intersection both extensions equal $f$. No value of the reciprocal at a possible pole outside the intervals is used.

## Sources

- The argument is derived here.
