# Connected sets

A subset $s$ of a topological space is connected when it is nonempty and preconnected. It is preconnected when, for any two open sets $u$ and $v$ with $s\subseteq u\cup v$ that each meet $s$, the set $s$ also meets $u\cap v$.

## Idea

A connected set cannot be split into two disjoint nonempty relatively open pieces. Continuous images of connected sets are connected, which is the source of the intermediate value theorem.

## Statements

- [Connected sets (`IsConnected`)](connected-sets.md)
- [Preconnected sets (`IsPreconnected`)](preconnected-sets.md): Serves the main definition: connected means nonempty and preconnected.

## In Mathlib

- [A preconnected set meeting a clopen set lies inside it](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Connected/Clopen.lean#L41 "IsPreconnected.subset_isClopen")
- [A continuous map that is open and closed, with finite fibres, into a space with finitely many connected components has a source with finitely many connected components](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Connected/CardComponents.lean#L83 "IsOpenMap.finite_connectedComponents_of_finite_preimage_singleton")
