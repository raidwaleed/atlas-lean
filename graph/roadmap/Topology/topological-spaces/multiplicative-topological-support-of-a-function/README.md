# Multiplicative topological support of a function

Let $f:X\to M$ be any function from a topological space into a set equipped with a distinguished element $1$. Its multiplicative topological support is the closure in $X$ of $\{x\in X:f(x)\ne1\}$. No topology on $M$ or continuity of $f$ is required.

## Idea

A point outside this closed set has a whole neighbourhood on which the function is identically one. Inside the support, even a point where the value is one cannot be separated from all the nonidentity values by a neighbourhood.

## Statements

- [Closure of the nonidentity locus (`mulTSupport`)](closure-of-the-nonidentity-locus.md)

## In Mathlib

- [For functions into a join-semilattice with a distinguished element $1$, the pointwise join of two functions with compact multiplicative support has compact multiplicative support](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Order/Support.lean#L32 "HasCompactMulSupport.sup")
