# Open image and pullback of geometric characters

Let $X,X'$ be smooth proper geometrically connected curves over a complete discretely valued field $K$ of characteristic zero with perfect residue field of characteristic $p$. Write $G_K=\operatorname{Gal}(\overline K/K)$ and $C=\widehat{\overline K}$. Let $\varphi:\Pi_{X'}\to\Pi_X^{(p)}$ be a continuous homomorphism over $G_K$ with open image. Its restriction to the geometric kernel induces $v:\Delta_{X'}^{(p)}\to\Delta_X^{(p)}$. Precomposition with $v$ is an injective $K$-linear map

$$\operatorname{Hom}_{G_K}(\Delta_X^{(p)},C(1))\longrightarrow\operatorname{Hom}_{G_K}(\Delta_{X'}^{(p)},C(1)).$$

Here the homomorphisms are continuous additive characters, equivariant for conjugation by arithmetic lifts and the twisted action on $C(1)$.

## Depends on

- [The degree-one Hodge–Tate extension of a smooth proper curve](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md) for the setting.
- [Homotopy exact sequence for the étale fundamental group](../homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md)
- [Cyclotomic character and Tate twists](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Hodge–Tate representations](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/hodge-tate-representations.md)
- [Kernel of a homomorphism from a group](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Pro-$p$ group](../../../../GroupTheory/profinite-and-topological-groups/free-pro-p-groups/is-pro-p.md)
- [Conjugation homomorphism from a group to its automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)
- [A homomorphism from a group is injective if and only if its kernel is trivial](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md): apply to the additive groups of characters.
- [The image of a group homomorphism is a subgroup](../../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)
- [Open subgroups have finite index in a compact group with separately continuous multiplication](../../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/open-subgroups-of-compact-groups.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Equality criterion for left cosets of a subgroup](../../../../GroupTheory/group-basics/left-coset-equality-criterion.md)
- [Natural cardinality under an injection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/natural-cardinality-under-an-injection.md)
- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md): $C(1)$ is torsion-free since it is a vector space in characteristic zero.

## Expansion

Put $D=\Delta_X^{(p)}$. The geometric restriction takes values in $D$, so factors through the maximal pro-$p$ quotient of $\Delta_{X'}$. Its image is

$$U=\varphi(\Pi_{X'})\cap D,$$

since any preimage of an element of $D$ maps to the identity in $G_K$. Thus $U$ is open in the compact group $D$. For an arithmetic lift in $\Pi_{X'}$, its image under $\varphi$ lifts the same Galois element. Applying equivariance to this image proves equivariance of the composite, and every lift in $\Pi_{X'}^{(p)}$ has such a representative. Linearity is pointwise.

Suppose $h\circ v=0$. Then $h$ vanishes on $U$. If $d$ is the finite number of left cosets, two of the $d+1$ cosets $\delta^iU$, $0\le i\le d$, agree. Hence $\delta^m\in U$ for some $m>0$ and $m h(\delta)=0$. This forces $h(\delta)=0$ for every $\delta$, without assuming $U$ normal.

## Sources

- The argument is derived here.
