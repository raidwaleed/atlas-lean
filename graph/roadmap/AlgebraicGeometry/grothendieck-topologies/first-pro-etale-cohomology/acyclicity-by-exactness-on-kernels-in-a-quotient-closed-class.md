# Acyclicity by exactness on kernels in a quotient-closed class

Let $G:\mathcal A\to\mathcal B$ be an additive left exact functor between abelian categories. Suppose $\mathcal A$ has enough injectives, meaning that every object embeds into an injective object. Let $\mathcal E$ be a class of objects of $\mathcal A$ containing all injectives and closed under quotients. Assume that for every short exact sequence

$$
0\longrightarrow K\longrightarrow B\longrightarrow C\longrightarrow0
$$

with $K\in\mathcal E$, the map $G(B)\to G(C)$ is epic. Then for every $X\in\mathcal E$ the augmentation $G(X)[0]\to G(I^\bullet)$ for any injective resolution of $X$ is a quasi-isomorphism. In particular $R^pG(X)=0$ for $p>0$.

## Depends on

- [Abelian categories](../../../CategoryTheory/additive-and-abelian-categories/abelian-categories/statement.md)
- [Additive functors](../../../CategoryTheory/additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md)
- [Left exact functors](../../../CategoryTheory/limits-and-colimits/preservation-and-creation/left-and-right-exact-functors/the-category-of-left-exact-functors.md)
- [Short exact complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/short-exact-complexes/statement.md)
- [Injective objects by extension](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md)
- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Injective resolutions as augmented complexes](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- [Quasi-isomorphisms](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)
- [Right derived functors from injective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)

## Proof depends on

- [Exactness as equality of image and kernel](../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/exactness-as-equality-of-image-and-kernel/statement.md)

## Expansion

Cut the resolution into short exact sequences at the successive images, starting with $X$. Identify each new image as a quotient of an injective. Check exactness after applying $G$ by factoring each differential through that image. This also identifies the comparison in degree zero.

## Sources

- The statement and argument are derived here.
