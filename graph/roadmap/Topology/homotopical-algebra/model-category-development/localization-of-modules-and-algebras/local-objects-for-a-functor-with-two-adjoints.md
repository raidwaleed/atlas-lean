# Local objects for a functor with two adjoints

Let $L\dashv U\dashv G$ be adjunctions of locally small categories,
with $U:\mathcal D\to\mathcal C$. Let $W$ be a class of arrows of
$\mathcal C$ containing the isomorphisms and satisfying two out of three:
if two of $f,g,gf$ for composable $f,g$ belong to $W$, so does the third.
Set $V=\{v:U(v)\in W\}$. Assume every component of the unit
$1_{\mathcal C}\to UL$ belongs to $W$.

1. The adjunction $U\dashv G$ restricts to an equivalence of the full
   subcategory of $V$-local objects with that of $W$-local objects.
   For every $W$-local $X$ the counit $UGX\to X$ is an isomorphism.
2. If $U$ reflects isomorphisms, $Y$ is $V$-local exactly when $UY$ is
   $W$-local. Without that extra hypothesis, the unit $Y\to GUY$ still
   belongs to $V$ whenever $UY$ is $W$-local.
3. If $u:UY\to X$ lies in $W$ and $X$ is $W$-local, its adjoint
   $Y\to GX$ belongs to $V$ and has $V$-local target.

No existence of local replacements is assumed.

## Depends on

- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [A predicate on the arrows of a category](../../../../CategoryTheory/morphism-and-object-properties/classes-of-morphisms/morphism-properties/definition.md)
- [Objects local for a class of morphisms](../../../../CategoryTheory/localization-of-categories/objects-local-for-a-class-of-morphisms/statement.md)
- [Full subcategories cut out by a predicate: definition](../../../../CategoryTheory/constructions-of-categories/full-subcategories-cut-out-by-a-predicate/statement.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)
- [Functors reflecting isomorphisms: definition](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/functors-reflecting-isomorphisms/statement.md)

## Proof depends on

- [Yoneda lemma, covariant form](../../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md): apply the covariant form in the opposite category to detect an isomorphism by maps into its two ends.

## Expansion

Distinguish the two units. The hypothesis concerns $1\to UL$, whereas
the map to a local object in item 2 is a component of $1\to GU$.

## Sources

The argument is derived here.
