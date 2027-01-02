# Sets and their Boolean algebra

A set of elements of a type $A$ is a record with one field, a predicate on $A$. Membership of $a$ means that this predicate holds at $a$.

## Idea

Every nonempty set contains a singleton. A singleton has no nonempty proper subset, so the minimal nonempty sets are exactly the singletons.

## Statements

- [A set as its membership predicate (`Set`)](a-set-as-its-membership-predicate.md).

## In Mathlib

- [Sets are equivalent to their membership predicates](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Set/Basic.lean#L75 "Set.memEquiv").
- [The complete atomic Boolean algebra on the subsets of a type](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Set/BooleanAlgebra.lean#L35 "Set.instCompleteAtomicBooleanAlgebra").
- [Membership in the complement is negated membership](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Set/Operations.lean#L116 "Set.mem_compl_iff").
- [The atoms of the inclusion order are exactly the singletons](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Order/Atoms.lean#L1119 "Set.isAtom_iff").
