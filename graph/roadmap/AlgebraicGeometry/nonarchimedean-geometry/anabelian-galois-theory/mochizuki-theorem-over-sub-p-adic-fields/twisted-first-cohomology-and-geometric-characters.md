# Twisted first cohomology and geometric characters

Let $X$ be a smooth proper geometrically connected curve over a complete discretely valued field $K$ of characteristic zero with perfect residue field of characteristic $p$. Write $G_K=\operatorname{Gal}(\overline K/K)$, $C=\widehat{\overline K}$, $D=\Delta_X^{(p)}$ for the geometric pro-$p$ group and $V_X=H^1_{\mathrm{\acute{e}t}}(X_{\overline K},\mathbb Q_p)$. There is a natural $C$-linear, $G_K$-equivariant isomorphism

$$C(1)\otimes_{\mathbb Q_p}V_X\simeq\operatorname{Hom}_{\mathrm{cont}}(D,C(1)).$$

The left side has the diagonal action. On additive characters the action is $(\sigma h)(\delta)=\sigma(h(\gamma^{-1}\delta\gamma))$, where $\gamma\in\Pi_X^{(p)}$ lifts $\sigma\in G_K$. Thus the fixed subspace corresponds to the characters satisfying $h(\gamma\delta\gamma^{-1})=\sigma(h(\delta))$. Pullback by a dominant $K$-morphism of such curves corresponds to precomposition with the induced geometric homomorphism.

## Depends on

- [The degree-one Hodge–Tate extension of a smooth proper curve](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md) for the setting.
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md)
- [Cyclotomic character and Tate twists](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Hodge–Tate representations](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/hodge-tate-representations.md)
- [Rational Cohomology](../../../grothendieck-topologies/l-adic-cohomology/ell-adic-cohomology/rational-cohomology.md)
- [Galois Cohomology Operator](../../../grothendieck-topologies/l-adic-cohomology/geometric-adic-galois-operators/galois-cohomology-operator.md): the pullback convention for the left action.
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Kernel of a homomorphism from a group](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Hausdorff space](../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Conjugation homomorphism from a group to its automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)

## Proof depends on

- [The étale fundamental group and first étale cohomology with finite coefficients](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md): item 2, including naturality in the finite coefficient group.
- [Inverse image of torsor classes](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/inverse-image-of-torsor-classes.md)
- [Homotopy exact sequence for the étale fundamental group](../homotopy-exact-sequence-for-etale-fundamental-group.md)
- [First pro-étale cohomology with ℓ-adic coefficients as a limit](../../../grothendieck-topologies/first-pro-etale-cohomology/first-pro-etale-cohomology-as-a-limit.md): item 2 for $X_{\overline K}$ and $\ell=p$, using geometric connectedness.
- [Limits of sets as compatible families: statement](../../../../CategoryTheory/examples-of-categories/the-category-of-sets/limits-of-sets-as-compatible-families/statement.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Reduction of a p-adic integer modulo a prime power](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md)
- [Kernel of reduction of p-adic integers modulo a prime power](../../../../RingTheory/valuation-rings/henselian-local-ring-criteria/kernel-of-prime-power-reduction.md)
- [Pro-$p$ group](../../../../GroupTheory/profinite-and-topological-groups/free-pro-p-groups/is-pro-p.md)
- [Additive coordinates on a proper curve group](additive-coordinates-on-a-proper-curve-group.md)
- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md): use the one-element basis of the scalar factor at each extension.

## Expansion

At level $m\ge1$ the torsor description gives continuous characters of the geometric group with values in $\mathbb Z/p^m\mathbb Z$. These factor uniquely through $D$. If a loop acts by translation on a torsor fibre, its action on a pulled-back fibre is translation by the value on the image loop. This proves the precomposition rule. For the left Galois action the transported fibre has $\delta$ acting as $\gamma^{-1}\delta\gamma$ on the original fibre: transport by $\gamma$ intertwines that loop with $\delta$. Changing the lift or the geometric path only conjugates the argument, which additive characters ignore.

Write $M=\operatorname{Hom}_{\mathrm{cont}}(D,\mathbb Z_p)$. Passing to compatible reductions identifies integral first cohomology with $M$: residues assemble pointwise into $p$-adic integers and detect continuity as in the coordinate construction. This identification is $\mathbb Z_p$-linear by reduction at every level. Thus $V_X=\mathbb Q_p\otimes_{\mathbb Z_p}M$ under this identification. The desired map sends

$$c\otimes(q\otimes\lambda)\longmapsto\bigl(\delta\longmapsto q\lambda(\delta)c\bigr).$$

Let $g$ be the genus of $X$. Evaluation on the same surface generators for $\mathbb Z_p$ and $C(1)$ identifies this map with extension of the coordinate basis to $C(1)^{2g}$, so it is bijective. Here $C(1)$ is used as a Hausdorff topological $\mathbb Z_p$-module, not as a pro-$p$ group. The formula itself uses no generators. The finite-level actions and the action on $c$ give precisely the stated action; setting $\sigma h=h$ gives the asserted fixed subspace.

## Sources

- The argument is derived here.
