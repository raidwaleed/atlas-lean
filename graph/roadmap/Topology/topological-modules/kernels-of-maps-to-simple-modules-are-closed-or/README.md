# Kernels of maps to simple modules are closed or dense

Let $R$ be a ring with a topology, $M$ a topological space and an $R$-module with continuous addition and jointly continuous scalar multiplication, and $N$ a simple $R$-module (nonzero with no proper nonzero submodules). For every $R$-linear map $f:M\to N$, the kernel is either closed in $M$ or dense in $M$. Neither continuity of $f$ nor a topology on $N$ is assumed.

## Idea

If the map is nonzero its image fills the simple target, so its kernel is a maximal proper submodule. Taking the closure gives a [closed submodule](../closed-linear-subspace.md); it either stays at the kernel or fills the entire domain.

## Statements

- [The closed-or-dense alternative for kernels (`LinearMap.isClosed_or_dense_ker`)](the-closed-or-dense-alternative-for-kernels.md)

## In Mathlib

- [The topological closure of a submodule bundled as a closed submodule](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Module/ClosedSubmodule.lean#L200 "Submodule.closure")
