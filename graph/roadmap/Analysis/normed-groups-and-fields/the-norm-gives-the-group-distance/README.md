# The norm gives the group distance

Let $G$ be a group with seminorm $\|\cdot\|$ and the associated pseudodistance $d$. For $a,b\in G$, $d(a,b)=\|a^{-1}b\|$, where $a^{-1}$ is the group inverse of $a$.

## Idea

Translating both inputs by $a^{-1}$ reduces the measurement to one from the identity.

## Statements

- [Distance as the norm of a group difference](distance-as-the-norm-of-a-group-difference.md) (`dist_eq_norm_inv_mul`)

## In Mathlib

- [The group and pseudometric data behind the distance formula](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Group/Defs.lean#L237 "SeminormedGroup") (`Analysis/Normed/Group/Defs`)
- [Continuity of the extended norm](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Group/Continuity.lean#L41 "continuous_eNorm") (`Analysis/Normed/Group/Continuity`)
- [A neighbourhood estimate for an additive group difference](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Group/Lemmas.lean#L38 "eventually_norm_sub_lt") (`Analysis/Normed/Group/Lemmas`)
- [Recognising isometric homomorphisms by norm preservation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Group/Uniform.lean#L123 "MonoidHomClass.isometry_iff_norm") (`Analysis/Normed/Group/Uniform`)
