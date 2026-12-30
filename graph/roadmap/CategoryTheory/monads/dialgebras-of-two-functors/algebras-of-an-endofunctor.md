# Algebras of an endofunctor

Let $F \colon \mathsf{C} \to \mathsf{C}$ be an endofunctor of a category $\mathsf{C}$. An *$F$-algebra* is an object $A$ of $\mathsf{C}$ with a morphism $a \colon FA \to A$, its *structure morphism*. No equation is required of $a$.

A morphism of $F$-algebras from $(A, a)$ to $(B, b)$ is a morphism $f \colon A \to B$ of $\mathsf{C}$ with $f \circ a = b \circ Ff$. With these morphisms the $F$-algebras form a category, and forgetting the structure morphism gives a functor from it to $\mathsf{C}$.

Source: Mathlib, [`CategoryTheory.Endofunctor.Algebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endofunctor/Algebra.lean#L39 "CategoryTheory.Endofunctor.Algebra"), with the morphisms `CategoryTheory.Endofunctor.Algebra.Hom` and the forgetful functor `CategoryTheory.Endofunctor.Algebra.forget` in the same file.
