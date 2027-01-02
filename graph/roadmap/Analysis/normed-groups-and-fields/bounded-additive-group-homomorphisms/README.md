# Bounded additive group homomorphisms

Between seminormed additive commutative groups $V,W$, a bounded additive group homomorphism is a function $f:V→W$ satisfying $f(u+v)=f(u)+f(v)$ and $‖f(v)‖≤C‖v‖$ for all $u,v\in V$, with a single real constant $C$ independent of the input.

## Idea

Additivity converts control at zero into control over differences everywhere. No scalar multiplication on either group is needed.

## Statements

- [An additive map with a uniform linear bound](an-additive-map-with-a-uniform-linear-bound.md) (`NormedAddGroupHom`)

## In Mathlib

- [Lifting a controlled surjectivity bound to a closure](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Group/ControlledClosure.lean#L34 "controlled_closure_of_complete") (`Analysis/Normed/Group/ControlledClosure`)
- [The induced homomorphism on completions](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Group/HomCompletion.lean#L66 "NormedAddGroupHom.completion") (`Analysis/Normed/Group/HomCompletion`)
