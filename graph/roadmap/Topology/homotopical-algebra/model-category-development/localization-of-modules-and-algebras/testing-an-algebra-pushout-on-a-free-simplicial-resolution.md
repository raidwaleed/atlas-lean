# Testing an algebra pushout on a free simplicial resolution

Work in a symmetric monoidal category $\mathcal V$ with countable
coproducts preserved by tensoring in either variable. Suppose either
the category of associative unital monoids or that of commutative
unital monoids is equipped with a model structure. In this category
write $U$ for the underlying object and suppose it has a left adjoint
$G$, the free functor. Let $\mathcal W$ be a class of
arrows of $\mathcal V$ containing all isomorphisms, closed under
composition and countable coproducts, satisfying two out of three,
and containing the images under $U$ of all weak equivalences of
monoids.

Let $i:A\to B$ be a cofibration with $A$ cofibrant and $Ui\in\mathcal W$.
Let $A\to C$ be any map with $C$ cofibrant. Assume the following.

1. There is an augmented simplicial object $D_\bullet\to C$ under $A$
   with $D_n\cong A\amalg G(X_n)$ under $A$. Its realization $|D|$ is
   cofibrant as a monoid and $|D|\to C$ is a weak equivalence.
2. Realization of $B\amalg_A D_\bullet$ identifies with
   $B\amalg_A |D|$ compatibly with the comparison from $D_\bullet$.
   Realization of this comparison carries levelwise membership in
   $\mathcal W$ after $U$ to membership in $\mathcal W$ after $U$.
3. In the associative case tensoring with $UA,UB,X_n$ preserves
   $\mathcal W$ on either side for each $n$. In the commutative case
   it suffices that tensoring with $UG(X_n)$ on the right preserves
   $\mathcal W$ for each $n$.

Then the underlying arrow of $C\to B\amalg_A C$ belongs to
$\mathcal W$.

## Depends on

- [Monoidal structures on categories](../../../../CategoryTheory/monoidal-categories/monoidal-structures-on-categories/statement.md)
- [Braiding a monoidal category](../../../../CategoryTheory/monoidal-categories/braided-and-symmetric-monoidal-categories/braiding-a-monoidal-category/statement.md)
- [Internal monoid structures](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/internal-monoid-structures/statement.md)
- [Commutative monoid objects](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/commutative-monoid-objects/statement.md)
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Lifting and factorization for three map classes](../model-category-structures/lifting-and-factorization-for-three-map-classes.md)
- [Structured arrows from a fixed object: definition](../../../../CategoryTheory/constructions-of-categories/comma-slice-and-arrow-categories/structured-arrows-from-a-fixed-object/statement.md)
- [Limit of a diagram: a cone with the universal property](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md): dually, the colimit universal property for discrete diagrams.
- [Existence of a pullback](../../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullbacks-of-cospans/existence-of-a-pullback.md): dually, the universal property of a pushout.
- [Diagram model structures and realization](../diagram-models-realization.md)
- [A predicate on the arrows of a category](../../../../CategoryTheory/morphism-and-object-properties/classes-of-morphisms/morphism-properties/definition.md)

## Proof depends on

- [Adjoining free generators by alternating tensor words](adjoining-free-generators-by-alternating-tensor-words.md): the degreewise coproduct descriptions.
- [Gluing weak equivalences of spans with one cofibration](gluing-weak-equivalences-of-spans-with-one-cofibration.md)

## Expansion

Use the same generator object $X_n$ on both sides in degree $n$.
The identifications need not make the face maps free on maps of
generators. For the augmentation compare the two spans with fixed
$A\to B$.

## Sources

The argument is derived here.
