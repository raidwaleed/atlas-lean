# Two measurable branches for a real multiplier

Let $\mu$ be a finite positive Borel measure on $\mathbb R$. Let $E_1,E_2$ be disjoint Borel sets covering $\mathbb R$, and let $q,b_1,b_2:\mathbb R\to\mathbb R$ be Borel maps with $b_j(q(x))=x$ for $\mu$-almost every $x\in E_j$. Write $\nu_j=q_*(\mu|_{E_j})$. On complex $L^2$ spaces the map

$$V:L^2(\mu)\longrightarrow L^2(\nu_1)\oplus L^2(\nu_2),\qquad Vh=(h\circ b_1,h\circ b_2)$$

is unitary. For every real Borel function $a$ it satisfies

$$V M_{a\circ q} V^{-1}=M_a^{(1)}\oplus M_a^{(2)},$$

where each $M$ denotes multiplication on the maximal domain of vectors whose product is square integrable, and the superscript selects the measure $\nu_j$. The two image measures need not be mutually singular. The formulas use Borel representatives.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The measure restricted to a subset](../../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Separation by a measurable set](../../../../MeasureTheory/absolute-continuity-densities/mutually-singular-measures/separation-by-a-measurable-set.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [A norm-preserving semilinear map](../../../banach-spaces/normed-spaces/linear-isometries-of-normed-spaces/a-norm-preserving-semilinear-map.md)
- [Maximal multiplication operator on $L^2$](../../integral-and-multiplication/free-laplacian/maximal-multiplication-operator.md): take $d=1$ and finite Borel measures.

## Proof depends on

- [Strongly measurable function](../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md)
- [The quotient of almost everywhere strongly measurable functions](../../../../MeasureTheory/lp-spaces/almost-everywhere-strongly-measurable-functions/the-quotient-of-almost-everywhere-strongly-measu.md)
- [Second-countable topological space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): for the scalar target $\mathbb C$.
- For complex-valued functions, measurability and strong measurability agree (Mathlib, `stronglyMeasurable_iff_measurable`).
- [Composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Pasting two measurable maps on a measurable set](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Integration against an image measure](../../integral-and-multiplication/pushforward-coordinates-for-real-multipliers/integration-against-an-image-measure.md): for any nonnegative Borel $F$, $\int F\,d\nu_j=\int_{E_j}F(q(x))\,d\mu(x)$.
- [Restricting the measure computes an indicator seminorm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/indicators-in-lp-spaces/restricting-the-measure-computes-an-indicator-se.md)
- [Integrating the pointwise inner product](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Polarization identity for a real or complex inner product](../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md)
- Splitting a nonnegative integral over a disjoint measurable union (Mathlib, `MeasureTheory.lintegral_union`).

## Expansion

Paste $g_j(q(x))$ on $E_j$ to invert $V$. Test the compositions under the two image measures, not pointwise off the images. Apply the integral formula also with the weight $|a|^2$, allowing infinite values of the integrals.

## Sources

Derived here from the linked results.
