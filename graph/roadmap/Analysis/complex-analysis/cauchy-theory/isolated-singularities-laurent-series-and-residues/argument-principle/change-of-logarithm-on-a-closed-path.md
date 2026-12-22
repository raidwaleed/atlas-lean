# Change of logarithm along a closed path

Let $\gamma:[0,1]\to\mathbb C$ be a continuous path with $\gamma(0)=\gamma(1)$, continuously differentiable on each closed piece of a finite partition. Let $f$ be holomorphic on an open neighbourhood of the trace of $\gamma$, with $f(\gamma(t))\ne0$ for all $t$. Write $\eta=f\circ\gamma$.

There exists a continuous logarithm along the path, that is, a continuous $L:[0,1]\to\mathbb C$ with $e^{L(t)}=\eta(t)$ for every $t$. For any such $L$, its real part is $\log|\eta(t)|$ and has net change zero. Its imaginary part $\theta(t)=\operatorname{Im}L(t)$ is a continuous argument, so $\eta(t)=|\eta(t)|e^{i\theta(t)}$, and

$$
\oint_\gamma \frac{f'(z)}{f(z)}\,dz
=\oint_\eta \frac{dw}{w}
=L(1)-L(0)
=i\bigl(\theta(1)-\theta(0)\bigr).
$$

The logarithm is chosen on the parameter interval, not on the trace. Its endpoint values need not agree. The first integral sums the integrals of $f'(\gamma(t))\gamma'(t)/f(\gamma(t))$ over the pieces, and the second uses $\eta'(t)/\eta(t)$.

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Continuous map](../../../../../Topology/topological-spaces/continuous-map.md)
- [Partition of an interval](../../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)
- [Logarithmic derivative of a complex function](complex-logarithmic-derivative.md)
- [Complex exponential in real coordinates](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Lifting a nonvanishing map through the exponential](../../continuous-logarithms-on-simply-connected-domain/lifting-a-nonvanishing-map-through-the-exponenti.md): existence of a logarithm on the parameter interval.
- [Modulus of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): the real part of the lift.
- [Holomorphic functions are infinitely differentiable](../../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md): continuity of $f'$ near the trace.
- [Change of variables in a complex line integral](../../contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md): the reciprocal integral over the image path.
- [Subdivision of a path subordinate to an open cover](../../../../../Topology/not-yet-classified/path-open-cover-grid/exists-subordinate-path-grid.md): subintervals on which a single local logarithm suffices.
- [Derivative of the principal logarithm on the slit plane](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): a local primitive of $1/w$.
- [Chain rule](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): derivatives on rotated slit planes.
- [Fibres of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md): the ambiguity in each local logarithm is an integer multiple of $2\pi i$.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): constancy of a continuous integer-valued difference in turns on a subinterval.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): endpoint differences on the individual smooth pieces.

## Sources

- K. J. Åström and R. M. Murray, [*Feedback Systems: An Introduction for Scientists and Engineers*](https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf#page=365), 2nd ed., Princeton University Press, 2021, electronic edition v3.0i (3 October 2018), §10.2, proof of Theorem 10.3, p. 10-13, for the change of logarithm and the cancellation of the real part.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=110), version 1.10 (5 November 2026), §4.5, Lemma 4.5.3 and proof, p. 110, for continuous arguments and local branches; [§5.4, discussion of Theorem 5.4.1](https://www.jirka.org/ca/ca.pdf#page=137), p. 137, for the closed-path identities. Lebl requires regular smooth pieces for path integration (§3.1, Definition 3.1.1, p. 52).
