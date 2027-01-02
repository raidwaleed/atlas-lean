# Analytic maps on normed spaces

Let $E,F$ be normed spaces over a nontrivially normed field $K$. A function $f:E→F$ is analytic at $x$ if there are continuous multilinear coefficients $p_n$ and a positive radius $r$ at most their radius of convergence such that for each $‖h‖<r$ the series with terms $p_n(h,…,h)$ sums to $f(x+h)$.

## Idea

The coefficients must reproduce the function throughout a ball, not merely approximate its increments to arbitrarily high finite order at the centre.

## Statements

- [A convergent local multilinear expansion](a-convergent-local-multilinear-expansion.md) (`AnalyticAt`)

## In Mathlib

- [Constant functions have a local expansion with only a degree-zero term](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Analytic/Constructions.lean#L58 "analyticAt_const") (`Analytic/Constructions`)
- [Forgetting an ℓᵖ norm on a pair gives an analytic map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Analytic/WithLp.lean#L29 "WithLp.analyticOn_ofLp") (`Analytic/WithLp`)
- [On an open set, relative and neighbourhood analyticity agree](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Analytic/Within.lean#L86 "IsOpen.analyticOn_iff_analyticOnNhd") (`Analytic/Within`)
