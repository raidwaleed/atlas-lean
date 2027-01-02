/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Support

/-!
# Recovering supported commutators from local agreement

Suppose a subgroup can imitate the action of `K` on a region `J`, but the imitating elements
may also act outside `J`. A subgroup element supported in `J` which displaces the support of `K`
lets us recover actual commutators of `K`, not just their restrictions to `J`.
-/

@[expose] public section

namespace ThompsonSpreadOne

open Equiv
open scoped commutatorElement

private theorem supported_commutes {X : Type*} {J : Set X} {a f c : Perm X}
    (ha : Set.EqOn a f J) (hc : ∀ p ∉ J, c p = p) : Commute (f⁻¹ * a) c := by
  apply Perm.Disjoint.commute
  intro p
  by_cases hp : p ∈ J
  · left; simp [Perm.mul_apply, ha hp]
  · exact Or.inr (hc p hp)

private theorem fixed_commutator {X : Type*} {p : X} {f g : Perm X} (hf : f p = p)
    (hg : g p = p) : ⁅f, g⁆ p = p := by
  have hfi : f⁻¹ p = p := Perm.inv_eq_iff_eq.mpr hf.symm
  have hgi : g⁻¹ p = p := (Perm.inv_eq_iff_eq.mpr hg.symm)
  simp [commutatorElement_def, Perm.mul_apply, hfi, hgi, hf, hg]

private theorem commutator_mul_drop {G : Type*} [Group G] (f : G) {d c : G}
    (h : Commute d c) : ⁅f * d, c⁆ = ⁅f, c⁆ := by
  simp [commutatorElement_mul_left_eq_conj_mul, h.commutator_eq]

/-- A displacer supported inside the region of agreement promotes local representatives to
membership of the full derived subgroup of the group they represent. -/
theorem commutators_of_displaced_support {X : Type*} (H K : Subgroup (Perm X))
    {I J : Set X} (hIJ : I ⊆ J) (hs : ∀ f ∈ K, ∀ p ∉ I, f p = p)
    (hreps : ∀ f ∈ K, ∃ a ∈ H, Set.EqOn a f J)
    {c : Perm X} (hc : c ∈ H) (hcJ : ∀ p ∉ J, c p = p) (hd : ∀ p ∈ I, c p ∉ I) :
    ⁅K, K⁆ ≤ H := by
  apply Subgroup.commutator_le.mpr
  intro f hf g hg
  obtain ⟨a, ha, haf⟩ := hreps f hf
  obtain ⟨b, hb, hbg⟩ := hreps g hg
  have hac : ⁅a, c⁆ = ⁅f, c⁆ := by
    simpa using commutator_mul_drop f (supported_commutes haf hcJ)
  have hfcs (p : X) (hp : p ∉ J) : ⁅f, c⁆ p = p :=
    fixed_commutator (hs f hf p (fun hi => hp (hIJ hi))) (hcJ p hp)
  have hbc : ⁅⁅f, c⁆, b⁆ = ⁅⁅f, c⁆, g⁆ := by
    have h := (supported_commutes hbg hfcs).symm.commutator_eq
    calc
      _ = ⁅⁅f, c⁆, g * (g⁻¹ * b)⁆ := by simp
      _ = _ := by rw [commutatorElement_mul_right_eq_mul_conj, h]; simp
  have hdis : Commute (c * f⁻¹ * c⁻¹) g := by
    apply Perm.Disjoint.commute
    intro p
    by_cases hp : p ∈ I
    · left
      have hq : c⁻¹ p ∉ I := fun h => hd (c⁻¹ p) h (by simpa using hp)
      change c (f⁻¹ (c⁻¹ p)) = p
      rw [hs f⁻¹ (K.inv_mem hf) _ hq]
      exact c.apply_symm_apply p
    · exact Or.inr (hs g hg p hp)
  have hfg : ⁅⁅f, c⁆, g⁆ = ⁅f, g⁆ := by
    simpa only [commutatorElement_def f c, mul_assoc] using commutator_mul_drop f hdis
  rw [← hfg, ← hbc, ← hac]
  exact H.commutator_le_self (Subgroup.commutator_mem_commutator
    (H.commutator_le_self (Subgroup.commutator_mem_commutator ha hc)) hb)

end ThompsonSpreadOne
