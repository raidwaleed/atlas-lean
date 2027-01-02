# Diagonal density for a measure-defined quadratic form on an interval

Let $m$ be Lebesgue measure on $I=[0,1]$ and let $\nu$ be a finite
positive Borel measure on $I$. Write $\nu=w\,m+\nu_s$, where $w$ is
nonnegative and integrable and $\nu_s\perp m$. Put $\mu=(1+w)m$.
All function spaces here are complex. On the continuous representatives
in $H=L^2(I,m)$ define

$$
q(f)=\int_I |f|^2\,d\nu,\qquad \|f\|_q^2=\|f\|_H^2+q(f).
$$

Write $[f]_\lambda$ for the class of $f$ modulo equality almost
everywhere for the measure $\lambda$. The map

$$
C(I;\mathbb C)\longrightarrow L^2(I,\mu)\oplus L^2(I,\nu_s),
\qquad f\longmapsto ([f]_\mu,[f]_{\nu_s})
$$

is a linear isometry for the form norm and has dense range in the
Hilbert direct sum. For every pair $(u,v)$ there is a single sequence
of continuous functions converging to $u$ in $L^2(I,\mu)$ and to $v$
in $L^2(I,\nu_s)$. Thus the map extends uniquely to a surjective linear
isometry from the form-norm completion onto this sum, also when
$\nu_s=0$.

## Depends on

- [Hilbert space](hilbert-space.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Finite Hilbert direct sum](../hilbert-direct-sum-finite.md)
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Mutually singular measures](../../../MeasureTheory/absolute-continuity-densities/mutually-singular-measures/separation-by-a-measurable-set.md)
- [Shifted norm of a semibounded Hermitian form](../../operator-theory/spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/shifted-norm-of-a-semibounded-form.md), with lower bound zero.

## Proof depends on

- [Continuous functions equal almost everywhere for a measure of full support](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md), using the full support of $m$ on $I$.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md), for the sum measure extended by zero to the real line.
- [Completeness of $L^p$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Isometric extension along maps with dense range](../../../Probability/markov-chains/autoregressive-processes/spectral-analysis-of-stationary-series/isometric-extension-along-maps-with-dense-range.md)

## Expansion

Separate the uniqueness of the continuous representative in $H$ from
simultaneous approximation of two classes. Use a measurable carrier of
$\nu_s$, which need not be a set of atoms.

## Related topics

- [Completing the squared point-evaluation form](completion-of-the-squared-point-evaluation-form.md) treats the special case $\nu=\delta_c$ for $c\in I$.

## Sources

The diagonal density and completion for a general finite positive
measure are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=92), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.3, printed pp. 80–81 (not read; unverified), for the form-norm completion, the sequential closability criterion and the point-evaluation example, and printed p. 81 (not read; unverified), for the exercise on the extra scalar in that example.
