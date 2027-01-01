# Jacobi sums

Let $R$ be a finite commutative ring and $A$ a commutative ring. A multiplicative character $R\to A$ preserves multiplication and one and vanishes on nonunits. For multiplicative characters $\chi,\psi:R\to A$, define

$$J(\chi,\psi)=\sum_{x\in R}\chi(x)\psi(1-x).$$

## Idea

The input and its complement always add to one. Interchanging the two amounts to reindexing the finite sum by $x\mapsto1-x$.

## Statements

- [Pairing two multiplicative characters at complementary inputs](pairing-two-multiplicative-characters-at-complem.md) — `jacobiSum`.

## In Mathlib

- [`jacobiSum_comm`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/JacobiSum/Basic.lean#L55 "jacobiSum_comm") — symmetry in the two characters.
