# Continuous maps and evaluation

For topological spaces $X$ and $Y$, a continuous map from $X$ to $Y$ is a function $X\to Y$ together with a proof that it is continuous.

## Idea

Bundling the function with its continuity makes the continuous maps a type of their own, which can carry a topology for which evaluating a map at a point is continuous.

## Statements

- [Bundled continuous maps (`ContinuousMap`)](bundled-continuous-maps.md)
- [Jointly continuous evaluation (`ContinuousEval`)](jointly-continuous-evaluation.md): Serves the main definition: it names the property that topologies on spaces of maps are asked to have.
- [Precomposition as a continuous linear map](precomposition-as-a-continuous-linear-map.md): A fixed continuous map acts on spaces of continuous functions by composition on the right.

## In Mathlib

- [The constant map with a given value as a continuous map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/Basic.lean#L86 "ContinuousMap.const")
- [Evaluation at each fixed point is continuous in the map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Hom/ContinuousEvalConst.lean#L34 "ContinuousEvalConst")
