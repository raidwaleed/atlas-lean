# Theta constants of level r determine the period matrix up to the symplectic group

Let $g \ge 1$ be an integer and $r \ge 2$ an even integer. For $\tau$ in the
[Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
$\mathfrak{S}_g$, consider the $r^{2g}$ values at $z = 0$

$$\theta_{(m_1, m_2)}(\tau, 0), \qquad m_1, m_2 \in \Bigl\{0, \frac{1}{r}, \dots, \frac{r - 1}{r}\Bigr\}^g,$$

of the
[theta functions with characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md).
They do not all vanish, so they are the homogeneous coordinates, in a fixed order of the pairs $(m_1,
m_2)$, of a point $N_r(\tau)$ of $\mathbb{P}^{r^{2g} - 1}(\mathbb{C})$. If $\tau, \tau' \in \mathfrak{S}_g$
satisfy

$$N_r(\tau) = N_r(\tau'),$$

then there is $\gamma \in \operatorname{Sp}_{2g}(\mathbb{Z})$ with $\tau' = \gamma \cdot \tau$, for the
action described with the [period matrices](../period-matrices.md). Equivalently, the principally
polarized complex abelian varieties $\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$ and
$\mathbb{C}^g / (\mathbb{Z}^g + \tau' \mathbb{Z}^g)$ are isomorphic.

The converse is not claimed: $\gamma \cdot \tau$ and $\tau$ can have different points $N_r$.

## Depends on

- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for the
  action of $\operatorname{Sp}_{2g}(\mathbb{Z})$ and the polarization of $\mathbb{C}^g / (\mathbb{Z}^g +
  \tau \mathbb{Z}^g)$

## Proof depends on

- [Quasi-periodicity of the Riemann theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-add-int-cast-and-add-mul-v.md)
- [The Riemann theta function is holomorphic in $z$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/differentiable-riemann-theta.md)
- [The Riemann form of an invertible sheaf on a complex abelian variety](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the line bundle whose sections are the multiples of the Riemann theta function
- [The Riemann form is positive definite exactly for ample sheaves](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md),
  for the ampleness of this line bundle
- [$H_\tau$ is positive definite](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form-pos.md)
- [The Appell–Humbert form is the Riemann form with its arguments swapped](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form-eq-riemann-form.md)
- [GAGA](../../../hodge-theory/complex-analytic-spaces-and-gaga/general-analytic-geometry/gaga.md), by which this
  line bundle is algebraic and its analytic sections, and those of its powers, are the algebraic ones
- [Abelian varieties embedded by a fourth or higher power are intersections of quadrics](../../rigidity-line-bundles-and-duality/abelian-varieties-are-intersections-of-quadrics.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  morphisms that preserve the origin
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for the
  isomorphism classes as orbits of $\operatorname{Sp}_{2g}(\mathbb{Z})$
- [Lower bound for half-integral theta constants](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md), since the half-integral grid is contained in the level grid for even $r$.
- [Theta functions of a given order and their residue basis](order-theta-functions-and-their-residue-basis.md)
- [Characteristic coordinates at division points](characteristic-coordinates-at-division-points.md)
- [Sampling double-order theta functions at square level](sampling-double-order-theta-functions-at-square-level.md)
- [Hilbert's Nullstellensatz](../../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md), on affine charts to identify the two reduced closed images from their complex points.
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), items 2 and 3, for pullback of the homomorphism of a line bundle.
- [Homomorphisms and Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md), item 2, to cancel $r^2$ in the polarization identity.

## Expansion

Compare the statement and conventions with the two works below. Put $n=r^2$. Use the characteristic basis of $T_n$ in the specified order, not a basis up to an arbitrary change of theta coordinates. Its projective values at all $n$-division points follow from the value at zero by the same monomial matrices for both period matrices. A quadric in these coordinates gives an element of $T_{2n}$. Sampling detects whether it vanishes identically, hence determines the quadrics of the image.

Recover the common closed image from those quadrics. The two embeddings match the origins, so the resulting isomorphism is a group homomorphism. The hyperplane bundle identifies the $n$th powers of the theta bundles; cancel $n$ on homomorphisms to the dual, not on line bundles. Apply the period classification.

## Related topics

- [Theta Nullwerte of the theta embedding](theta-nullwerte.md), which identifies $N_r(\tau)$ with the image
  of the origin under a theta embedding of level $r$

## Sources

- The statement in this form and its proof are derived here.
- D. Mumford, "On the equations defining abelian varieties. I", Inventiones Mathematicae 1 (1966),
  287–354, <https://doi.org/10.1007/BF01389737>, for theta constants as coordinates of abelian varieties
  with a theta structure.
- J.-I. Igusa, *Theta Functions*, Grundlehren 194, Springer, 1972, Chapters IV and V, for the equations of
  abelian varieties and for theta constants.
