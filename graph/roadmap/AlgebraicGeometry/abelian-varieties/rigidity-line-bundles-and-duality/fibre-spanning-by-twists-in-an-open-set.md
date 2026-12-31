# Fibre spanning by twists in an open set

Let $E$ be a vector bundle on a complex abelian variety $A$. Suppose $H^i(A,E\otimes\alpha)=0$ for all $i>0$ and all $\alpha\in A^\vee(\mathbb C)$. For every nonempty Zariski open $U\subseteq A^\vee$, the images of

$$H^0(A,E\otimes\alpha)\otimes\alpha_0^\vee\longrightarrow E_0,\qquad \alpha\in U(\mathbb C),$$

together span the fibre at the origin. Here $\alpha_0^\vee$ is the dual of the one-dimensional fibre.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties
- [Dual abelian variety](dual-abelian-variety.md), for the variety of twists and the normalized Poincaré bundle.

## Proof depends on

- [Fourier–Mukai functor](../../schemes-and-morphisms/derived-categories-of-coherent-sheaves/fourier-mukai/fourier-mukai.md), with kernel the normalized Poincaré bundle. Use Mukai inversion for abelian varieties as an input: this functor on bounded coherent derived categories is an equivalence.
- Cohomology and base change for a projective family with a coherent sheaf flat over the base: if higher cohomology vanishes on every closed fibre over a complex variety, higher direct images vanish and the direct image is locally free with formation commuting with passage to fibres.

## Expansion

Check the normalization and inversion theorem in the source. A nonzero functional annihilating these images would give a nonzero map from $E$ to the skyscraper at zero. Its transform is a map of vector bundles which vanishes on $U$. Use integrality of the dual variety and faithfulness of the transform.

## Sources

- S. Mukai, Nagoya Mathematical Journal 81 (1981), 153–175, for Fourier–Mukai inversion.
