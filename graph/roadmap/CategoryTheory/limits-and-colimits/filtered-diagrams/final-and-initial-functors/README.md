# Final and initial functors

A functor $F:C\to D$ is final if for each object $d$ of $D$ the category of arrows $d\to F(c)$ is connected: it is nonempty and any two objects are joined by a zigzag. A morphism from $u:d\to F(c)$ to $v:d\to F(c')$ is an arrow $a:c\to c'$ with $F(a)\circ u=v$.

## Idea

In an increasing sequence, discarding the odd stages does not affect the colimit: every stage maps to an even one, and any two later even stages have a common successor. Finality captures the same freedom to change index category.

## Statements

- [The final functor condition](the-final-functor-condition.md) — `CategoryTheory.Functor.Final`.
- [The initial functor condition](the-initial-functor-condition.md) — `CategoryTheory.Functor.Initial`. The dual statement serves the limit version of the change-of-index criterion, with the comparison arrows reversed.

## In Mathlib

- [Finality from filtered arrow categories — `CategoryTheory.Functor.final_of_isFiltered_structuredArrow`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Filtered/Final.lean#L55 "CategoryTheory.Functor.final_of_isFiltered_structuredArrow")
- [Finality of the first comma projection — `CategoryTheory.Comma.final_fst_of_isConnected_structuredArrow`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Comma/Final.lean#L103 "CategoryTheory.Comma.final_fst_of_isConnected_structuredArrow")
- [A finality criterion over each target object — `CategoryTheory.Functor.final_of_final_costructuredArrowToOver`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Comma/StructuredArrow/Final.lean#L79 "CategoryTheory.Functor.final_of_final_costructuredArrowToOver")
