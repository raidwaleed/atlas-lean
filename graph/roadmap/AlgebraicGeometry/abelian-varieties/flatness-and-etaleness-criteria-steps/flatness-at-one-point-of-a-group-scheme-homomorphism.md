# Flatness at one point of a group scheme homomorphism

Let $G$ and $H$ be group schemes of finite type over a field $k$, and let
$f \colon G \to H$ be a homomorphism over $k$. Suppose that at some point $x \in G$, not
necessarily closed, the induced map of local rings
$\mathcal{O}_{H,f(x)} \to \mathcal{O}_{G,x}$ is flat. Then $f$ is flat at every point of $G$.

## Proof sketch

The [flat locus is open](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/is-open-set-of-flat-localization-at-prim.md) on Noetherian affine charts. For passage to an algebraic closure, use [flatness after extension of scalars](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-after-extending-scalars.md). There [the shearing automorphism](../../schemes-and-morphisms/group-schemes-and-hopf-algebras/group-schemes-over-a-field/shear-iso.md) gives translations by rational points; by [preservation of multiplication](preserves-multiplication.md), the homomorphism is compatible with them. The [density of rational points over an algebraically closed field](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/points-and-sections-of-schemes/dense-set-of-exists-section-of-is-alg-cl.md) is applied to closed subsets with their reduced scheme structure. Flatness descends on affine charts, as [a faithfully flat tensor factor reflects exactness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/exactness-before-tensoring.md).

## Remarks

The statement uses:

- [Group schemes over a base](group-schemes-over-a-base.md), for homomorphisms

## Sources

- J.-E. Bertin, [*Généralités sur les schémas en groupes*](https://webusers.imj-prg.fr/~patrick.polo/SGA3/Exp6B-13oct24.pdf),
  in *Schémas en groupes* (SGA 3), tome I, Société Mathématique de France, 2011, Exposé VI B,
  corrected version of 13 October 2024: §1.1 (translations) and Proposition 1.3, (i) ⇒ (ii),
  pp. 333–334 (flatness, with the base ring a field and both groups of finite type).
