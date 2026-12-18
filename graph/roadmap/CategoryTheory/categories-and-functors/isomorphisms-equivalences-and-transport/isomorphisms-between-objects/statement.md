# Isomorphisms between objects: definition

An isomorphism from $X$ to $Y$ in a category consists of arrows $f:X\to Y$ and $g:Y\to X$ with $g\circ f=1_X$ and $f\circ g=1_Y$.

Source: Mathlib, [`CategoryTheory.Iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Iso.lean#L54 "CategoryTheory.Iso").

## Remarks

The source's claims beyond the statement above. Let $X$ and $Y$ be objects of a [category](../../category.md). A morphism $f:X\to Y$ is an *isomorphism* if there is a morphism $g:Y\to X$ with $g\circ f=1_X$ and $f\circ g=1_Y$. The objects $X$ and $Y$ are *isomorphic*, written $X\cong Y$, if there is an isomorphism $X\to Y$ (Riehl).

## Sources

- Emily Riehl, Category Theory in Context, Aurora: Dover Modern Math Originals, Dover Publications, 2016, for the two terms defined under Remarks.
