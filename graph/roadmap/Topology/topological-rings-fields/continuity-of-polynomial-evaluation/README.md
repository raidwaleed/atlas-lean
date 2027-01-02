# Continuity of polynomial evaluation

Let $R$ be a topological semiring: addition and multiplication are jointly continuous. For every polynomial $p$ over $R$, the function $x\mapsto p(x)$ from $R$ to itself is continuous. No commutativity of multiplication or separation assumption on the topology is required.

## Idea

A polynomial requires only finitely many additions and multiplications of constants and the input. There is no convergence hypothesis on an infinite sum to check.

## Statements

- [Continuous evaluation of a polynomial (`Polynomial.continuous`)](continuous-evaluation-of-a-polynomial.md)

## In Mathlib

- [Continuous evaluation in a family of variables over a commutative topological semiring](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/MvPolynomial.lean#L31 "MvPolynomial.continuous_eval")
