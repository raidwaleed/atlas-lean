# One diagonal coefficient controls every right-regular coefficient map

Let $G$ be a locally compact Hausdorff unimodular group with a regular
left Haar measure $\mu$. Let $\pi$ be a strongly continuous unitary
representation on a nonzero complex Hilbert space $H$, irreducible with
respect to closed invariant subspaces. Use inner products linear in the
first argument and write $c_{\xi,\eta}(g)=\langle\pi(g)\xi,\eta\rangle$.
For $\eta\in H$ set

$$
D_\eta=\{\xi\in H:c_{\xi,\eta}\in L^2(G,\mu)\},\qquad
T_\eta:D_\eta\to L^2(G,\mu),\quad T_\eta\xi=[c_{\xi,\eta}].
$$

The domain $D_\eta$ is an invariant linear subspace, and $T_\eta$ is a
closed linear operator. It intertwines $\pi$ with the right regular action:

$$
T_\eta\pi(h)\xi=R(h)T_\eta\xi,\qquad (R(h)F)(g)=F(gh)
\quad(h\in G,\ \xi\in D_\eta).
$$

Whenever $D_\eta\ne\{0\}$, it equals $H$ and $T_\eta$ is bounded. Its
modulus $|T_\eta|=(T_\eta^*T_\eta)^{1/2}$ is then a nonnegative scalar
multiple of the identity. For $\eta=0$ the map is zero on all of $H$.

In particular, if $c_{v,v}\in L^2(G,\mu)$ for one $v\ne0$, then
$D_\eta=H$ for every $\eta$. All coefficients are square-integrable
and every $T_\eta$ is bounded. For $\eta\ne0$ its polar factor is an
isometric intertwiner. Composing this factor with $JF(g)=F(g^{-1})$
gives an embedding into the left regular representation
$(L(h)F)(g)=F(h^{-1}g)$. Neither second countability of $G$ nor
separability of $H$ is required.

## Depends on

- [Unitary and regular representations](unitary-representations-and-representations-of-compact-groups.md)
- [Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md), [regularity](../../MeasureTheory/measures/regular-measures/radon-measures/regular.md) and [the space $L^2$](../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Closedness of a partial linear map](../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md) and [polar decomposition of closed operators](../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md), for the modulus, its domain and the polar factor.

## Proof depends on

- [Bounded commutants and intertwiners](bounded-commutants-and-intertwiners-of-irreducible-unitary-representations.md), applied to a bounded graph coordinate.
- [Inversion and exchange of coefficient vectors](inversion-and-exchange-of-square-integrable-coefficients-without-separability.md)
- [Cauchy–Schwarz](../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) and [integration of nonnegative series](../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md), for the closed graph.
- [Graph projection](../../Analysis/operator-theory/closed-graph-transform/closed-graph-projection.md), [domain and value of its coordinates](../../Analysis/operator-theory/closed-graph-transform/closed-graph-transforms-domain-value.md), [their inner product identity](../../Analysis/operator-theory/closed-graph-transform/closed-graph-transforms-inner-gram.md) and [injectivity of the first coordinate](../../Analysis/operator-theory/closed-graph-transform/closed-graph-first-transform-injective.md)
- [Polarization](../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md) and [self-adjoint spectral calculus on arbitrary Hilbert spaces](../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), with the inner product arguments reversed for the convention here.

## Proof sketch

$T_\eta$ is closed: if $\xi_n\to\xi$ and $T_\eta\xi_n\to F$ in
$L^2(G,\mu)$, then $c_{\xi_n,\eta}\to c_{\xi,\eta}$ pointwise, and a
subsequence converges to $F$ almost everywhere. If $D_\eta\ne\{0\}$, it
is dense by irreducibility, and $|T_\eta|$ is a positive self-adjoint
operator commuting with $\pi(G)$, hence a scalar by its spectral
projections. So $D_\eta=H$ and $T_\eta$ is bounded.

If $c_{v,v}$ is square-integrable for one $v\ne0$, then $D_v=H$. By
inversion $v\in D_\xi$ for every $\xi\in H$, so $D_\xi=H$ too. This step
from one coefficient to all of them uses that $G$ is unimodular.

## Expansion

Distinguish the positive scalar in the first coordinate of the graph
projection from the possibly zero scalar in the modulus. The domain
question precedes the use of bounded operators on all of $H$.

## Sources

The proof is derived here. These credits concern the setting of
Godement's and Dixmier's [orthogonality relations](../reductive-groups-over-local-fields/representations-of-real-reductive-groups/discrete-series-and-formal-degrees.md) and the link to the
regular representation.

- A. L. Carey, [*Square-integrable representations of non-unimodular groups*](https://doi.org/10.1017/S0004972700036728), Bull. Austral. Math. Soc. 15 (1976), 1–12, §1 (not read; unverified), for unimodular orthogonality, and §2 (not read; unverified), for the left regular realization, the cyclic embedding by a positive-definite convolution square root and the diagonal coefficient criterion.
- For the original orthogonality argument, as cited by Carey: R. Godement, C. R. Acad. Sci. Paris 225 (1947), 521–523 and 657–659 (not read; unverified).
- A. I. Shtern, [*Integrable representation*](http://encyclopediaofmath.org/index.php?title=Integrable_representation&oldid=51797), *Encyclopedia of Mathematics*, revision 51797, orthogonality relations for unimodular groups (not read; unverified).
- As cited by Shtern: G. Warner, *Harmonic analysis on semi-simple Lie groups* I, Springer, 1972, §4.5.9 (not read; unverified), and S. A. Gaal, *Linear analysis and representation theory*, Springer, 1973, Chapter VII (not read; unverified).
