# Compactly supported measures from resolvent samples at infinity

Let $\mu$ be a finite complex Borel measure supported on $[-R,R]$, with $R>0$. Let $m_j=\int x^j\,d\mu(x)$ for $j\ge0$, $M=|\mu|(\mathbb R)$, and use the resolvent convention $F(z)=\int (x-z)^{-1}\,d\mu(x)$ for $|z|>R$. These integrals are taken over $[-R,R]$, which carries $\mu$; there the integrands are bounded and continuous. Exact values of $F$ on any sequence $z_k\in\mathbb C$ with $|z_k|>R$ and $|z_k|\to\infty$ determine $\mu$ among finite complex Borel measures supported on $[-R,R]$. No angular or spacing condition on the samples is required.

More precisely, after $m_0,\ldots,m_{n-1}$ have been recovered, define

$$
 A_n(z)=-z^{n+1}\left(F(z)+\sum_{j=0}^{n-1}\frac{m_j}{z^{j+1}}\right),\qquad n\ge0,
$$

with an empty sum when $n=0$. Then, for $|z|>R$ and with the limit taken along the samples,

$$
 |A_n(z)-m_n|\le\frac{M R^{n+1}}{|z|-R},\qquad m_n=\lim_{k\to\infty}A_n(z_k).
$$

In particular two compactly supported finite complex Borel measures are equal if the differences of their transforms at the points $z_k$, for all large $k$ where both transforms are defined, are $o(|z_k|^{-N})$ as $k\to\infty$, for every positive integer $N$; here the transform of a measure supported on $[-R',R']$ is given by the formula for $F$, read over $[-R',R']$, for $|z|>R'$.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md)
- [Total variation of a vector measure](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/variation.md)
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md)
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Eventual bounds at every positive scale](../../../asymptotic-analysis/little-o-along-a-filter/eventual-bounds-at-every-positive-scale.md)
- [A complex sequence limit in real coordinates](../../../sequences-and-series/coordinate-tests-for-complex-convergence/a-complex-sequence-limit-in-real-coordinates.md): convergence convention: test the modulus of the difference against each positive tolerance.

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): enlarging a carrying interval only shrinks its null complement.
- [Changing the carrying interval in a complex integral](changing-the-carrying-interval-in-a-complex-integral.md): pass to a common larger interval only for samples outside both radii.
- [Finite remainder for the resolvent of a complex measure](finite-remainder-for-the-resolvent-of-a-complex-measure.md): subtract $m_n$ to leave the integral with denominator $z-x$.
- [Triangle inequality for pseudometric distance](../../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): for $|x|\le R$, $|z-x|\ge |z|-R$.
- [A multiplicative norm inducing the metric](../../../normed-groups-and-fields/normed-division-rings/a-multiplicative-norm-inducing-the-metric.md): the absolute value of the quotient is at most $R^{n+1}/(|z|-R)$, and the zero extension satisfies the same bound.
- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md): apply with the bounded remainder kernel on the line.
- [Vector space of scalar measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/space.md): take the difference of the measures on the common interval.
- [Total variation of a vector measure](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/variation.md): every piece of a partition of its complement has zero mass for both measures, hence for their difference.
- [Additivity in the complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-add-measure.md)
- [Complex homogeneity in the measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-smul-measure.md): apply with scalar $-1$.
- [Vanishing moments of a complex measure on an interval](vanishing-moments-of-a-complex-measure-on-an-interval.md): apply to the difference measure once all its moments vanish.
- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md): in the last step decompose both signed coordinates of the difference.
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): the determinacy input in that reduction concerns finite positive measures on a common interval.

## Expansion

The remainder bound above tends to zero for fixed $n$: for tolerance $\epsilon>0$ it suffices that $|z_k|>R+MR^{n+1}/\epsilon$. Thus $-z_k F(z_k)$ first recovers $m_0$; after recovering the lower moments the displayed expression for $A_n$ recovers $m_n$.

For uniqueness take a common carrying interval and let $\rho$ be the difference of the two measures. On the tail of the sequence its transform $F_\rho$ is the difference of the given transforms. Inductively suppose $m_j(\rho)=0$ for $j<n$, with no assumption when $n=0$. Then

$$A_n^\rho(z_k)=-z_k^{n+1}F_\rho(z_k).$$

The little-o hypothesis with $N=n+1$ makes its modulus eventually at most any positive tolerance. The remainder estimate makes its distance from $m_n(\rho)$ arbitrarily small too, so the triangle inequality gives $m_n(\rho)=0$. This proves equality of the measures; exact agreement of samples is a special case.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.62), printed p. 112, for the Borel transform convention, and §3.4, Problem 3.29, printed p. 128, for that transform on complex measures.

- B. Simon, *The classical moment problem as a self-adjoint finite difference operator*, Adv. Math. 137 (1998), 82–203; arXiv:math-ph/9906008v1, §4, Proposition 4.13 and (4.29), p. 42. For a probability measure these give the expansion on the imaginary axis, the finite geometric remainder identity and recovery of successive moments.

The explicit uniform bound away from the carrying interval, arbitrary sample sequences tending to infinity, extension to complex measures and the little-o uniqueness test along such a sequence are derived here.
