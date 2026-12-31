# Trace-class operators in irreducible unitary representations of a semisimple Lie group

Let $G$ be a connected semisimple real [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md) with finite centre and let $dx$ be a [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) on $G$. Let $\pi$ be an irreducible unitary representation of $G$ on a complex Hilbert space $H$: a homomorphism from $G$ to the group of unitary operators on $H$ such that $x \mapsto \pi(x)v$ is continuous for every $v \in H$, where $H \ne 0$ and $0$ and $H$ are the only closed subspaces that all operators $\pi(x)$ map into themselves.

Then for every smooth function $f : G \to \mathbb{C}$ with compact support the bounded operator $\pi(f)$ on $H$ with

$$\pi(f) v = \int_G f(x) \, \pi(x) v \, dx \qquad (v \in H)$$

is of [trace class](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md).

## Expansion

Let $K$ be a maximal compact subgroup of $G$. It is connected. Let $\Omega$ be minus the sum of the squares of an orthonormal basis of the Lie algebra of $K$ for an inner product that is invariant under $K$. On the isotypic part $H(\tau)$ of $H$ for an irreducible representation $\tau$ of $K$, the operator $\Omega$ acts as a number $c_\tau \ge 0$. By Harish-Chandra's bound for the multiplicities, $H(\tau)$ has dimension at most $(\dim \tau)^2$. Integration by parts gives, for each integer $m \ge 0$, a smooth function $f_m$ with compact support such that the projection of $\pi(f)v$ to $H(\tau)$ is $(1 + c_\tau)^{-m}$ times the projection of $\pi(f_m)v$. So $\pi(f) = B_m \pi(f_m)$, where $B_m$ is the operator that is $(1 + c_\tau)^{-m}$ on each $H(\tau)$. The operator $B_m$ is of trace class for large $m$, because the sum of $(\dim \tau)^2 (1 + c_\tau)^{-m}$ over all $\tau$ is finite; this sum is the trace of the power $(1 + \Omega)^{-m}$ on $L^2(K)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Harish-Chandra's article for the theorem that these operators are of trace class, compare the assumptions on the group and on the representation with it and give the place.

## Depends on

- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [Strongly Continuous Unitary Representation](../../../../Analysis/operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)

## Proof depends on

- [Admissible representations of real reductive groups](../../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/admissible-representations-of-real-reductive-groups.md), for the bound of the multiplicities when $G$ comes from a real algebraic group; for all connected semisimple groups with finite centre it is a theorem of Harish-Chandra
- [Smooth vectors and K-finite vectors of continuous representations](../../smooth-and-k-finite-vectors.md)
- [Isotypic decomposition of a unitary representation of a compact group](../../representations-of-compact-groups/isotypic-decomposition-of-unitary-representations.md)
- [Irreducible unitary representations of a compact group are finite dimensional](../../representations-of-compact-groups/finite-dimensionality-of-irreducible-unitary-representations.md)
- [Lie groups: the exponential map, closed subgroups and maximal compact subgroups](../../lie-groups-exponential-map-and-maximal-compact-subgroups.md), for the maximal compact subgroup and its connectedness
- [The trace-class ideal and its cyclic trace](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Related topics

- [Characters, principal series and the Langlands classification for real reductive groups](../../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/principal-series-of-real-reductive-groups.md)

## Sources

- Harish-Chandra, *Representations of semisimple Lie groups. III*, Transactions of the American Mathematical Society 76 (1954), 234–253 (not read; unverified).
- M. F. Atiyah and W. Schmid, *A geometric construction of the discrete series for semisimple Lie groups*, Inventiones Mathematicae 42 (1977), 1–62 (not read; unverified).
