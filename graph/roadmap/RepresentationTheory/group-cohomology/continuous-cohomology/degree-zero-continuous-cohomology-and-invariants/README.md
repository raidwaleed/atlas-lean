# Degree-zero continuous cohomology and invariants

Let $G$ be a topological group, $k$ a ring equipped with a topology, and $A$ a topological $k$-module on which $G$ acts by continuous $k$-linear maps. No continuity in the group variable is assumed. The degree-zero continuous cohomology of $G$ with coefficients in $A$ is isomorphic, as a topological $k$-module, to the submodule of vectors fixed by every element of $G$, with its subspace topology.

## Idea

A degree-zero cocycle has no independent group arguments: evaluation identifies its data with one vector. The condition surviving in degree zero is invariance under the action.

## Statements

- [The degree-zero cohomology isomorphism](the-degree-zero-cohomology-isomorphism.md) — `ContinuousCohomology.zeroIso`.

## In Mathlib

- [`TopRep.homogeneousCochains`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RepresentationTheory/Homological/ContCohomology/Basic.lean#L117 "TopRep.homogeneousCochains") — the homogeneous cochain complex defining the cohomology.
- [`ContinuousCohomology.map`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean#L151 "ContinuousCohomology.map") — the induced maps for change of group and coefficients.
