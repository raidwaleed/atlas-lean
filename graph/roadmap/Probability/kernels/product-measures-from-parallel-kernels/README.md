# Product measures from parallel kernels

For s-finite kernels $P:X\to Y$ and $Q:U\to V$, their parallel composition at $(x,u)$ is the product measure $P(x)\times Q(u)$ on $Y\times V$. Here an s-finite kernel is a countable sum of finite kernels.

## Idea

The two inputs may vary separately. Taking them to be the same input recovers the common-input product construction, unlike a sequential transition that uses the first output as information.

## Statements

- [Parallel composition at a pair of inputs](parallel-composition-at-a-pair-of-inputs.md) (`ProbabilityTheory.Kernel.parallelComp_apply`)

## In Mathlib

- [`ProbabilityTheory.Kernel.prod`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/Prod.lean#L51 "ProbabilityTheory.Kernel.prod"): product of two transitions starting at the same input.
