# The even Clifford subalgebra

For a quadratic form on a module over a commutative ring, the even Clifford subalgebra is the subalgebra spanned by products of an even number of generating vectors in the Clifford algebra. The empty product is its unit.

## Idea

Multiplying words of even length gives another even word. Replacing two equal vector factors by their quadratic value also preserves parity.

## Statements

- [Degree zero for the parity grading](degree-zero-for-the-parity-grading.md) (`CliffordAlgebra.even`)

## In Mathlib

- [`CliffordAlgebra.evenEquivEvenNeg`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/CliffordAlgebra/EvenEquiv.lean#L249 "CliffordAlgebra.evenEquivEvenNeg"): equivalence between the even subalgebras for a form and its negative.
- [`CliffordAlgebra.evenOdd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean#L34 "CliffordAlgebra.evenOdd"): the two parity components of the Clifford algebra.
