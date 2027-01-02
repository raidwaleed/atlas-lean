# Right derivation along a localization

Let $L:C\to D$ localize a class $W$ of arrows of $C$ and let $F:C\to H$. A functor $G:D\to H$ with $\alpha:F\to GL$ is right derived if it is a left Kan extension: for each functor $K:D\to H$, every natural transformation $F\to KL$ factors uniquely through $\alpha$ by a natural transformation $G\to K$.

## Idea

When $F$ already inverts $W$, it descends directly. Otherwise the universal comparison specifies how to map from $F$ to all functors that descend.

## Statements

- [Right derivation along a localization](statement.md) (`CategoryTheory.Functor.IsRightDerivedFunctor`)

## In Mathlib

- Pointwise right derivability at a specified $X$: existence of the pointwise left Kan extension along the localization $Q$ at $Q(X)$: [`CategoryTheory.Functor.HasPointwiseRightDerivedFunctorAt`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/Derived/PointwiseRightDerived.lean#L46 "CategoryTheory.Functor.HasPointwiseRightDerivedFunctorAt").
