# The rational numbers as a dense subspace of the real line

The inclusion $\mathbb Q\to\mathbb R$ with the usual topologies is a dense embedding: it is injective, the rational topology is the topology induced by the inclusion, and its image is dense in $\mathbb R$.

## Idea

Every open interval of reals contains a rational, which gives density. A limit of rationals can be irrational, so the embedding induces the usual topology on the rationals but its image is not closed in the real line.

## Statements

- [The rationals embed densely into the real line (`Rat.isDenseEmbedding_coe_real`)](the-rationals-embed-densely-into-the-real-line.md)

## In Mathlib

- [Compact subsets of the rational subspace have empty interior there](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Instances/RatLemmas.lean#L50 "Rat.interior_compact_eq_empty")
