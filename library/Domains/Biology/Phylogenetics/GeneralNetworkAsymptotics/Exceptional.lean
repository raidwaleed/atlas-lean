/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.OnePair
import Mathlib.Algebra.BigOperators.Fin

/-! # Comparing vertex counts with the number of marked trees -/

@[expose] public noncomputable section
namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted Finset

variable {k n ℓ : ℕ}

/-- On valid matrices, exceptional means exactly not tree-child. -/
theorem exceptional_iff {M : NetworkMatrix n} (h : Valid k M) : Exceptional M ↔ ¬ TreeChild M :=
  ⟨fun e ht => e.elim (· ht) (h.simple ht), Or.inl⟩

/-- The vertex-labelled count splits into the tree-child and exceptional counts. -/
theorem vertex_split (k n : ℕ) : vertexCount k n (fun _ => True) =
    vertexCount k n TreeChild + vertexCount k n Exceptional := by
  classical
  rw [vertex_eq, vertex_eq, vertex_eq, ← Nat.card_sum]
  let A := Matrices k n (fun _ => True)
  let P := fun x : A => TreeChild x.val
  have e₁ : {x : A // P x} ≃ Matrices k n TreeChild :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun M => Valid k M ∧ True) TreeChild).trans
      (Equiv.subtypeEquivRight fun _ => by simp)
  have e₂ : {x : A // ¬ P x} ≃ Matrices k n Exceptional :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun M => Valid k M ∧ True)
      (fun M => ¬ TreeChild M)).trans
      (Equiv.subtypeEquivRight fun M => by
        by_cases h : Valid k M
        · simp [h, exceptional_iff h]
        · simp [h])
  exact Nat.card_congr ((Equiv.sumCompl P).symm.trans (Equiv.sumCongr e₁ e₂))

/-- No matrix of a binary network has even order. -/
theorem vertex_even (k n : ℕ) (hn : Even n) (P : NetworkMatrix n → Prop) :
    vertexCount k n P = 0 := by
  rw [vertex_eq]
  refine Nat.card_eq_zero.mpr (.inl ⟨fun M => ?_⟩)
  have := M.property.1.size
  obtain ⟨m, hm⟩ := hn
  omega

private abbrev Decorated (k n : ℕ) := Σ M : Matrices k n TreeChild, Fiber k M.val

private theorem decorated_card (k n : ℕ) : Nat.card (Decorated k n) =
    vertexCount k n TreeChild * (2 ^ k * k.factorial) := by
  classical
  rw [vertex_eq, Nat.card_sigma, sum_const_nat (fun M _ => card_fiber M.property.1 M.property.2),
    card_univ, Nat.card_eq_fintype_card]

private theorem decorated_upper (k n : ℕ) : Nat.card (Decorated k n) ≤ Nat.card (Regular k n) := by
  refine Nat.card_le_card_of_injective (fun x : Decorated k n => x.2.val) ?_
  rintro ⟨M, c⟩ ⟨N, d⟩ h
  change c.val = d.val at h
  have hg := c.property
  rw [h] at hg
  have he : M = N := Subtype.ext (hg.matrix d.property)
  subst N
  rw [show c = d from Subtype.ext h]

private theorem decorated_lower (hk : 1 ≤ k) (n : ℕ) : Nat.card {c : Regular k n // Good c} ≤
    Nat.card (Decorated k n) := by
  classical
  choose f hf using fun x : {c : Regular k n // Good c} => good_matrix hk x.property
  exact Nat.card_le_card_of_injective
    (fun x => (⟨⟨f x, (hf x).1⟩, x.val, (hf x).2⟩ : Decorated k n))
    (fun _ _ e => Subtype.ext (congrArg (fun y => y.2.val) e))

/-- For `k ≥ 1`, the tree-child count times `2^k k!` is at most the regular count and
falls short of it by no more than the bad count. -/
theorem tree_child_bounds (hk : 1 ≤ k) (n : ℕ) :
    vertexCount k n TreeChild * (2 ^ k * k.factorial) ≤ Nat.card (Regular k n) ∧
    Nat.card (Regular k n) ≤ vertexCount k n TreeChild * (2 ^ k * k.factorial) +
      Nat.card (Bad (Fin n) (Index k)) := by
  classical
  rw [← decorated_card]
  refine ⟨decorated_upper k n, ?_⟩
  have he := Nat.card_congr (Equiv.sumCompl (Good (V := Fin n) (I := Index k)))
  rw [Nat.card_sum] at he
  exact he.ge.trans (Nat.add_le_add_right (decorated_lower hk n) _)

private abbrev Defect (k n ℓ : ℕ) :=
  Bad (Fin n) (Index k) ⊕ Collision (Fin n) (Index k) ℓ

private def represents (M : NetworkMatrix n) : Defect k n ℓ → Prop
  | .inl c => Restores M c.val.val.1 c.val.val.2
  | .inr z => Restores M (marks z.2.1.val) z.2.2.val.val

private theorem defect_exists (hk : 1 ≤ k) (hn : n + 1 = 2 * ℓ + 2 * k)
    (M : Matrices k n Exceptional) : ∃ z : Defect k n ℓ, represents M.val z := by
  rcases any_deletion M.property.1 hn with ⟨c, hc⟩ | ⟨z, hz⟩
  · have hb : ¬ Good c := by
      intro hg
      obtain ⟨N, ⟨-, ht⟩, hN⟩ := good_matrix hk hg
      exact (exceptional_iff M.property.1).mp M.property.2 ((hN.matrix hc) ▸ ht)
    exact ⟨.inl ⟨c, hb⟩, hc⟩
  · exact ⟨.inr z, hz⟩

/-- Exceptional matrices of order `n` with `n + 1 = 2ℓ + 2k` and `k ≥ 1` are bounded by
bad regular codes plus collision records. No division by a fiber size is needed. -/
theorem exceptional_bound (hk : 1 ≤ k) (hn : n + 1 = 2 * ℓ + 2 * k) :
    vertexCount k n Exceptional ≤ Nat.card (Bad (Fin n) (Index k)) +
      Nat.card (Collision (Fin n) (Index k) ℓ) := by
  classical
  rw [vertex_eq, ← Nat.card_sum]
  choose f hf using defect_exists hk hn
  refine Nat.card_le_card_of_injective f fun M N e => ?_
  have h := hf M
  rw [e] at h
  have g := hf N
  cases hz : f N <;> rw [hz] at h g <;> exact Subtype.ext (Restores.matrix h g)

end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
