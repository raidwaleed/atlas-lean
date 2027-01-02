# A rectangle for a mapped Loewner increment

For a continuous real driver $W$ on $[0,\infty)$ let $g_t:H_t\to\mathbb H$ be the maximal chordal Loewner maps with coefficient $2$, where $H_t$ is the surviving domain in the open upper half-plane. Fix $t\ge0$ and $h>0$. For every $z\in H_t\setminus H_{t+h}$, the point $w=g_t(z)$ satisfies

$$\min_{t\le s\le t+h}W(s)\le\operatorname{Re}w\le\max_{t\le s\le t+h}W(s),\qquad 0<\operatorname{Im}w\le2\sqrt h.$$

The rectangle is in the coordinates at time $t$, without subtracting $W(t)$.

## Depends on

- [A complex coordinate of strictly positive height](../../../Analysis/complex-analysis/geometric-function-theory/the-open-complex-upper-half-plane/a-complex-coordinate-of-strictly-positive-height.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Maximal Loewner maps](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-maps.md)
- [Unswallowed domain of the Loewner flow](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-unswallowed-domain.md)
- [Maximal chordal Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/satisfies-maximal-loewner-equation.md)
- [Loewner hull](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-swallowed-set.md)
- [Chordal Loewner vector field](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/loewner-field.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Lifetime of a point under the Loewner flow](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-lifetime.md)
- [Maximal Loewner trajectory](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-curve.md)
- [Maximal solution of the chordal Loewner equation](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-maximal-forward-exists.md)
- [Time shift of a Loewner forward solution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/time-shift.md)
- [Concatenation of Loewner forward solutions](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/append.md)
- [Unswallowed domain equals the forward-extension domain](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/maximal-solutions-of-the-chordal-loewner-equatio/loewner-unswallowed-domain-eq-set-of-has.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): apply to the driver and its negative.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Squared norm of a complex number](../../../Analysis/complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md)
- `StatMech.SLE.loewnerUnswallowedDomain_add_eq`: restart at a surviving time.
- `StatMech.SLE.mem_loewnerUnswallowedDomain_of_driverBarrier` and `StatMech.SLE.mem_loewnerUnswallowedDomain_of_driverLowerBarrier`: survival strictly beyond either horizontal barrier.
- `StatMech.SLE.mem_loewnerUnswallowedDomain_of_lt_im_sq_div_eight`: a point of height $Y$ survives every duration less than $Y^2/8$.

## Sources

- The result is derived here.
- `library/MathlibExt/Analysis/Complex/Loewner/LoewnerMaximal.lean`: `StatMech.SLE.loewnerUnswallowedDomain_add_eq` (lines 1400–1405), `StatMech.SLE.mem_loewnerUnswallowedDomain_of_driverBarrier` (lines 1001–1009), `StatMech.SLE.mem_loewnerUnswallowedDomain_of_driverLowerBarrier` (lines 1011–1019), `StatMech.SLE.mem_loewnerUnswallowedDomain_of_lt_im_sq_div_eight` (lines 967–970).
