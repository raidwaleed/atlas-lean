# Smoothness of polynomial maps

Let $E,F$ be normed spaces over a nontrivially normed field $K$. If $f:E→F$ is continuously polynomial at each point of $S⊆E$ (it is locally given by a finite series of continuous multilinear terms), then $f$ is $C^n$ on $S$ for every order $n$, including infinite and analytic order.

## Idea

Only finitely many degrees contribute locally. Repeated differentiation of those terms therefore poses no convergence question.

## Statements

- [Locally polynomial maps have all differentiability orders](locally-polynomial-maps-have-all-differentiabili.md) (`CPolynomialOn.contDiffOn`)

## In Mathlib

- [All orders of regularity for polynomial evaluation over a scalar algebra](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean#L25 "Polynomial.contDiff_aeval") (`ContDiff/Polynomial`)
