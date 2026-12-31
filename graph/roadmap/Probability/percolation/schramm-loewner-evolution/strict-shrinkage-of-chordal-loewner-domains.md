# Strict shrinkage of chordal Loewner domains

Let $W:[0,\infty)\to\mathbb R$ be continuous and let $g_t:H_t\to\mathbb H$ be the maximal chordal Loewner maps in the open upper half-plane, with $g_0(z)=z$ and $\partial_t g_t(z)=2/(g_t(z)-W(t))$. Thus $H_t$ consists of the points with lifetime strictly greater than $t$. For every $t\ge0$ and $h>0$,

$$H_{t+h}\subsetneq H_t.$$

No generating path or boundary limit is assumed.

## Depends on

- [A complex coordinate of strictly positive height](../../../Analysis/complex-analysis/geometric-function-theory/the-open-complex-upper-half-plane/a-complex-coordinate-of-strictly-positive-height.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Maximal chordal Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/satisfies-maximal-loewner-equation.md)
- [Maximal Loewner maps](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-maps.md)
- [Unswallowed domain of the Loewner flow](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-unswallowed-domain.md)
- [Lifetime of a point under the Loewner flow](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-lifetime.md)
- [Chordal Loewner vector field](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/loewner-field.md)

## Proof depends on

- [Maximal solution of the chordal Loewner equation](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-forward-exists.md)
- [Maximal Loewner maps solve the maximal Loewner equation](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-maps-satisfies-maximal-l.md)
- [Loewner map as a homeomorphism onto the half-plane](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-maps-homeomorph.md): $g_t(H_t)=\mathbb H$, so equal domains make the restarted map defined on all of $\mathbb H$.
- [Time shift of a Loewner forward solution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/time-shift.md)
- [Concatenation of Loewner forward solutions](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/append.md)
- [Restriction of a Loewner forward solution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/restrict.md)
- [Unswallowed domain equals the forward-extension domain](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-unswallowed-domain-eq-set-of-has.md)
- [Local existence and uniqueness for the chordal Loewner equation](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/loewner-local-exists-unique.md)
- [Schwarz lemma on the upper half-plane](../../../Analysis/complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/norm-le-norm-cayley-of-upper-half-plane.md)
- [Holomorphic function](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Squared norm of a complex number](../../../Analysis/complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a difference](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/derivative-of-a-difference.md)
- [Derivative of the reciprocal function](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-reciprocal-function.md)
- `StatMech.SLE.loewnerUnswallowedDomain_add_eq`: the domain after restarting the equation.
- `StatMech.SLE.loewnerMaximalMaps_differentiableOn`: holomorphy on the surviving domain.

## Sources

- The result is derived here.
- `library/MathlibExt/Analysis/Complex/Loewner/LoewnerMaximal.lean`: `StatMech.SLE.loewnerUnswallowedDomain_add_eq` (lines 1400–1405), `StatMech.SLE.loewnerMaximalMaps_differentiableOn` (lines 2154–2160).
