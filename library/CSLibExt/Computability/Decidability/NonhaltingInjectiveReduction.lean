/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.REComplete
public import CSLibExt.Computability.Decidability.TuringReducible

/-!
# Injective reductions to nonhalting on input zero

`haltingSet` consists of the numbers of the codes that halt on input `0`. The result is
`isPi_one_iff_injective_reduction_not_haltingSet`: a predicate `P` is in $\Pi_1$ exactly when it is
the preimage of the complement of `haltingSet` under a total computable injection
$\mathbb{N} \to \mathbb{N}$. That complement is in $\Pi_1$ and is not recursively enumerable.

## Proof

A predicate is in $\Pi_1$ exactly when its complement is recursively enumerable, which holds
exactly when the complement one-one reduces to `haltingSet`. The same injection reduces the
predicate to the complement of `haltingSet`. If that complement were recursively enumerable, it
would many-one reduce to `haltingSet`, which it does not.
-/

public section

namespace Cslib.Decidability

private theorem isPi_one_iff (P : ℕ → Prop) : IsPi 1 P ↔ REPred fun n ↦ ¬ P n := by
  rw [← sigma_one_eq_re]
  constructor
  · rintro ⟨Q, hQ, h⟩
    exact ⟨_, ComputablePred.not hQ, fun x ↦ by simp only [h, not_forall]⟩
  · rintro ⟨Q, hQ, h⟩
    exact ⟨_, ComputablePred.not hQ, fun x ↦ by rw [← not_exists, ← h, not_not]⟩

/-- **Injective reductions to nonhalting on input zero.** Let $H$ consist of the natural numbers
coding partial recursive functions that halt on input $0$, and put $N = \mathbb{N} \setminus H$.
For every predicate $P$ on $\mathbb{N}$ the following are equivalent:

1. $P$ is in the class $\Pi_1$ of the arithmetical hierarchy.
2. There is a total computable injection $u : \mathbb{N} \to \mathbb{N}$ such that, for every $n$,
   $P(n)$ holds exactly when $u(n) \in N$.

Moreover, $N$ is in $\Pi_1$ but is not recursively enumerable. The code is tested on input zero, not
on its own code number. -/
theorem isPi_one_iff_injective_reduction_not_haltingSet :
    (∀ P : ℕ → Prop, IsPi 1 P ↔
      ∃ u : ℕ → ℕ, Computable u ∧ Function.Injective u ∧ ∀ n, P n ↔ ¬ haltingSet (u n)) ∧
    IsPi 1 (fun n ↦ ¬ haltingSet n) ∧ ¬ REPred fun n ↦ ¬ haltingSet n := by
  refine ⟨fun P ↦ ?_, (isPi_one_iff _).2 (by simpa using rePred_haltingSet), fun h ↦
    not_manyOneReducible_not_halting (manyOneReducible_haltingSet h)⟩
  rw [isPi_one_iff, rePred_iff_oneOneReducible_haltingSet]
  constructor
  · rintro ⟨u, hu, hinj, h⟩
    exact ⟨u, hu, hinj, fun n ↦ by rw [← h, not_not]⟩
  · rintro ⟨u, hu, hinj, h⟩
    exact ⟨u, hu, hinj, fun n ↦ by simp only [h, not_not]⟩

end Cslib.Decidability
