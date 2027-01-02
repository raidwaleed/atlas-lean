# Discrete uniformity

A uniform space $X$ has discrete uniformity when its entourages are exactly the subsets of $X\times X$ containing the diagonal $\{(x,x):x\in X\}$.

## Idea

The subspace $\{1/n:n=1,2,\ldots\}$ of the real line has discrete topology: each point is isolated. Yet the gaps between consecutive points tend to zero, so no positive distance threshold captures only equal pairs. Its metric uniformity is not discrete.

## Statements

- [Exact equality as a test of closeness (`DiscreteUniformity`)](exact-equality-as-a-test-of-closeness.md)

## In Mathlib

- [Every map from a space with discrete uniformity to a uniform space is uniformly continuous](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/UniformSpace/DiscreteUniformity.lean#L77 "DiscreteUniformity.uniformContinuous").
