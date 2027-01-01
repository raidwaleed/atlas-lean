# Integer shifts of cochain complexes

For a preadditive category C and an integer n, the shift functor on integer-graded cochain complexes takes a complex $K$ to the complex with term $K^{i+n}$ in degree $i$ and differential (−1)ⁿ times the differential in K at degree i+n. A cochain map is sent to the map whose component at i is its original component at i+n.

## Idea

Shifting by one negates the differential. Shifting by one again cancels that sign, so the twice-shifted complex has the original differential displaced by two degrees.

## Statements

- [The shift on a cochain complex](the-shift-on-a-cochain-complex.md) — `CochainComplex.shiftFunctor`.

## In Mathlib

- [Quasi-isomorphisms in a shifted degree (`CochainComplex.quasiIsoAt_shift_iff`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/HomotopyCategory/ShiftSequence.lean#L123 "CochainComplex.quasiIsoAt_shift_iff")
