/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
import CSLibExt.TheoryOfComputation.HierarchyStrictness

/-!
# Existential projection in the arithmetical hierarchy

The pairing bijection is `Nat.pair`, as in `IsSigma`. At positive levels the projected
coordinate and the first existential witness fit in a single quantifier block.
-/

namespace Cslib.Decidability

/-- **Existential projection preserves positive levels of the arithmetical hierarchy.**
For every `n ≥ 1` and every `Σₙ` set `B` of natural numbers, the set of `x` for which
`Nat.pair x y ∈ B` for some natural number `y` is again `Σₙ`. -/
public theorem IsSigma.exists_pair {n : ℕ} (hn : 1 ≤ n) (B : Set ℕ)
    (hB : IsSigma n (· ∈ B)) : IsSigma n (fun x ↦ ∃ y, Nat.pair x y ∈ B) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n =>
    obtain ⟨Q, hQ, h⟩ := hB
    let g (u : ℕ) := Nat.pair (Nat.pair u.unpair.1 u.unpair.2.unpair.1) u.unpair.2.unpair.2
    have hg : Computable g :=
      computable_pair.comp (computable_pair.comp computable_unpair_fst
        (computable_unpair_fst.comp computable_unpair_snd))
        (computable_unpair_snd.comp computable_unpair_snd)
    refine ⟨_, (comp_closure n).2 Q hQ g hg, fun x ↦ ?_⟩
    simp only [g, Nat.unpair_pair]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz⟩ := (h _).mp hy
      exact ⟨Nat.pair y z, by simpa only [Nat.unpair_pair] using hz⟩
    · rintro ⟨w, hw⟩
      exact ⟨w.unpair.1, (h _).mpr ⟨w.unpair.2, hw⟩⟩

/-- **Failure at level zero.** There is a computable `Π₀` (equivalently `Σ₀`) set of
natural numbers whose existential projection under `Nat.pair` is `Σ₁` but not computable.
This is the level-zero instance of `Cslib.HierarchyStrictnessWanted.hierarchy_strict`
combined with the defining existential representation of `IsSigma 1`. -/
public theorem exists_noncomputable_projection :
    ∃ B : Set ℕ, IsPi 0 (· ∈ B) ∧ IsSigma 0 (· ∈ B) ∧
      IsSigma 1 (fun x ↦ ∃ y, Nat.pair x y ∈ B) ∧ ¬ IsSigma 0 (fun x ↦ ∃ y, Nat.pair x y ∈ B) := by
  obtain ⟨P, hP, hn⟩ := Cslib.HierarchyStrictnessWanted.hierarchy_strict 0
  obtain ⟨Q, hQ, h⟩ := hP
  refine ⟨{z | Q z}, hQ, hQ, ⟨Q, hQ, fun _ ↦ Iff.rfl⟩, ?_⟩
  exact fun hp ↦ hn (ComputablePred.of_eq hp fun x ↦ (h x).symm)

end Cslib.Decidability
