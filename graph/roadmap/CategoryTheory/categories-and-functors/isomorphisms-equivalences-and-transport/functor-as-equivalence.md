# A full, faithful and essentially surjective functor is an equivalence

Let $F \colon \mathsf{C} \to \mathsf{D}$ be a functor that is full, faithful and essentially surjective (every object of $\mathsf{D}$ is isomorphic to one of the form $F X$). Then $F$ is the forward functor of an equivalence of categories $\mathsf{C} \simeq \mathsf{D}$; its inverse is obtained by choosing, for each object $Y$ of $\mathsf{D}$, an object $X$ with $F X \cong Y$.

## Remarks

The source's claims beyond the statement above. Assuming the axiom of choice, a functor is an equivalence if and only if it is fully faithful and essentially surjective. More precisely, let $F \colon \mathsf{C} \to \mathsf{D}$ be a [functor](../functor.md). If $F$ is an [equivalence of categories](equivalence-of-categories.md), then $F$ is [full and faithful](../functors-and-their-composition/full-faithful-functor.md) and [essentially surjective on objects](../functors-and-their-composition/essentially-surjective-functor.md), meaning that every object $d$ of $\mathsf{D}$ is isomorphic to $Fc$ for some object $c$ of $\mathsf{C}$. Conversely, assuming the axiom of choice, if $F$ has all three properties, then $F$ is an equivalence of categories (Riehl).

## Proof sketch

Suppose first that $F$ is an equivalence. Given $G \colon \mathsf{D} \to \mathsf{C}$ and [natural isomorphisms](../functors-and-their-composition/natural-isomorphism.md) $\eta \colon 1 \cong GF$, $\epsilon \colon FG \cong 1$, the components $\epsilon_d$ give essential surjectivity. [Naturality](../natural-transformation.md) of $\eta$ gives $f = \eta_{c'}^{-1}\, GFf\, \eta_c$ for every $f \colon c \to c'$, so $F$, and likewise $G$, is faithful. For $g \colon Fc \to Fc'$, $f = \eta_{c'}^{-1}\, Gg\, \eta_c$ has $GFf = Gg$, hence $Ff = g$, and $F$ is full.

Conversely, by the [axiom of choice](../../../SetTheory/sets-functions-relations/axiom-of-choice/choice-for-indexed-families.md) pick for each $d$ an object $Gd$ and an [isomorphism](isomorphisms-between-objects/statement.md) $\epsilon_d \colon FGd \to d$. Full faithfulness defines $Gg$, for $g \colon d \to d'$, as the unique preimage of $\epsilon_{d'}^{-1} g\, \epsilon_d$, and $\eta_c$ as the preimage of $\epsilon_{Fc}^{-1}$, an isomorphism inverted by the preimage of $\epsilon_{Fc}$. Functoriality and naturality follow from faithfulness.

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot, Theorem 1.5.9.
- Tom Leinster, *Basic Category Theory*, Cambridge University Press, 2014, Proposition 1.3.18.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.Functor.asEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L627 "CategoryTheory.Functor.asEquivalence"), where [`CategoryTheory.Functor.IsEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L590 "CategoryTheory.Functor.IsEquivalence") means faithful, full and essentially surjective.
- Emily Riehl, Category Theory in Context, Aurora: Dover Modern Math Originals, Dover Publications, 2016, for both directions as stated under Remarks and for the proof sketch.
