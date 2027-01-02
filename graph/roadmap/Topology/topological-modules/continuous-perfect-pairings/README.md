# Continuous perfect pairings

Let $R$ be a commutative ring and $M,N$ be $R$-modules with additive group structures. Equip $R,M,N$ with topologies. A bilinear map $p:M\times N\to R$ is a continuous perfect pairing if it is jointly continuous and both assignments $x\mapsto p(x,-)$ and $y\mapsto p(-,y)$ are bijections onto the continuous linear functionals on $N$ and $M$, respectively.

## Idea

Each continuous functional on either side is represented by exactly one vector on the other. This assertion does not require the inverse representation maps to be continuous for any particular topology on the duals.

## Statements

- [Perfect representation of continuous linear functionals (`LinearMap.IsContPerfPair`)](perfect-representation-of-continuous-linear-func.md)

## In Mathlib

- [Evaluation is a continuous perfect pairing for a finite-dimensional Hausdorff topological vector space over a complete nontrivially normed field, with the dual carrying the strong topology of uniform convergence on bounded sets](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Module/TopDualPairing.lean#L40 "topDualPairing_isContPerfPair")
