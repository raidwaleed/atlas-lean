# Pointed Galois objects

Let $C$ be a Galois category and let $F:C\to\mathrm{FinSet}$ be a functor. A pointed Galois object for $F$ consists of an object $A$ of $C$, a point $a\in F(A)$, and the condition that $A$ is Galois. Thus $A$ is connected and its quotient by its automorphism group is terminal. No fiber-functor hypothesis on $F$ is required for this definition.

## Idea

Choosing a point turns a map out of the object into an element of its target fiber: apply the functor to the map and evaluate at the chosen point. These evaluation maps are the ones used to pro-represent a fiber functor.

## Statements

- [Choosing a point above a Galois object (`CategoryTheory.PreGaloisCategory.PointedGaloisObject`)](statement.md)

## In Mathlib

- For a fiber functor, the evaluation cocone of the pointed Galois objects is a colimit: [`CategoryTheory.PreGaloisCategory.PointedGaloisObject.isColimit`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Galois/Prorepresentability.lean#L180 "CategoryTheory.PreGaloisCategory.PointedGaloisObject.isColimit").
