# Multilinear maps

Let $\sigma:R\to S$ be a homomorphism of semirings, let $(M_i)_{i\in I}$ be a family of $R$-modules, and let $N$ be an $S$-module. A multilinear map over $\sigma$ is a function from the tuples $\prod_{i\in I}M_i$ to $N$ that is additive in each input separately. Multiplying one input by $r\in R$, with the others held fixed, multiplies the output by $\sigma(r)$.

## Idea

For a bilinear example, changing one input at a time gives linear increments. Changing both simultaneously can also produce a mixed term.

## Statements

- [Linearity independently in each input position](linearity-independently-in-each-input-position.md) (`MultilinearMap`)

## In Mathlib

- [`Module.Basis.ext_multilinear`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Multilinear/Basis.lean#L31 "Module.Basis.ext_multilinear"): testing equality of multilinear maps on tuples of basis vectors.
- [`Module.Finite.multilinearMap`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Multilinear/FiniteDimensional.lean#L68 "Module.Finite.multilinearMap"): finite generation of the module of multilinear maps.
