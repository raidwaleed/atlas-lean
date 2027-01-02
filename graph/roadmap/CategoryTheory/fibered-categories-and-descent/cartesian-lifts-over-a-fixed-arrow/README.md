# Cartesian lifts over a fixed arrow

Let $p:E\to B$ be a functor. An arrow $u:a\to b$ is a cartesian lift of $f:R\to S$ in the fixed-base-arrow sense if it projects to $f$ and every other $v:a'\to b$ over the same $f$ factors as $u\circ h$ for a unique $h:a'\to a$ over the identity of $R$.

## Idea

The comparison arrow stays in one fibre. Strong cartesianness tests more general composites in the base, not only arrows over the same $f$.

## Statements

- [Cartesian lifts over a fixed arrow: definition](statement.md) (`CategoryTheory.Functor.IsCartesian`)

## In Mathlib

- [A morphism lying over a specified base arrow](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/FiberedCategory/HomLift.lean#L56 "CategoryTheory.Functor.IsHomLift")
