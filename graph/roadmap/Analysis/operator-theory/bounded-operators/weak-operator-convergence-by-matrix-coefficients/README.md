# Weak operator convergence by matrix coefficients

Let $E$ be a module equipped with a topology and additive commutative group structure over a real- or complex-like field, and let $F$ be a Hilbert space over that field. Let $I$ be an index type, $L$ a filter on $I$, and $A:E→F$ a continuous linear map. A family of continuous linear maps $(T_i:E→F)_{i∈I}$ converges to $A$ along $L$ in the weak operator topology exactly when $⟪y,T_i x⟫→⟪y,Ax⟫$ along that filter for every $x∈E$ and $y∈F$.

## Idea

Fixing $x$ tests the image of one input. Pairing with $y$ then tests that image through a scalar observation, rather than requiring it to converge in norm.

## Statements

- [Testing weak operator convergence against two vectors](testing-weak-operator-convergence-against-two-ve.md) (`ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto`)

## In Mathlib

- [`ContinuousLinearMapWOT`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/LocallyConvex/WeakOperatorTopology.lean#L60 "ContinuousLinearMapWOT") — the space of continuous semilinear maps carrying the weak operator topology (`Mathlib/Analysis/LocallyConvex/WeakOperatorTopology`).
