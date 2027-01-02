# Regular part of the inverse square-lattice symbol

For $\xi=(\theta,\phi)\in[-\pi,\pi]^2$ put
$D(\xi)=4-2\cos\theta-2\cos\phi$ and $r=|\xi|$. Off zero, $D>0$.
For $H(\xi)=D(\xi)^{-1}-r^{-2}$ there is a constant $C$ such that

$$
|\partial_j^k H(\xi)|\le C r^{-k}
\qquad(0<r\le1,\ j=1,2,\ 0\le k\le3),
$$

where order zero denotes $H$ itself.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Complex cosine on the real axis](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [The successive derivative criterion](../../../Analysis/calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md)

## Proof depends on

- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): identify cosine as the real part on the unit circle.
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Equality of unit-circle exponentials](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): a nonzero angle in the fundamental interval cannot have cosine one.
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): apply at zero to cosine and its first three derivatives.
- [Complex derivative of cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md)
- [Complex derivative of sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Complex sine on the real axis](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of a pointwise reciprocal](../../../Physics/physical-cosmology/binary-pulsar-timing/derivative-of-a-pointwise-reciprocal.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Locally polynomial maps have all differentiability orders](../../../Analysis/calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md)

## Expansion

Bound the derivatives of $D-r^2$ through order three before differentiating $(r^2-D)/(r^2D)$. A bound on the values alone need not control the derivatives.

## Sources

Derived from the cosine expansion at zero and the reciprocal rule.
