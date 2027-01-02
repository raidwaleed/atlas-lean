/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp

/-!
# Weighted counts of fibers over orbits with finite stabilizer
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction

variable {G A X : Type*} [Group G] [MulAction G A] [MulAction G X]

open Classical in
private theorem transporterCard (x y : X) [Finite (stabilizer G x)] :
    {g : G | g • y = x}.Finite ∧
    ∑ᶠ g : G, (if g • y = x then (1 : ℝ) else 0) =
      if orbitRel G X x y then (Nat.card (stabilizer G x) : ℝ) else 0 := by
  classical
  by_cases h : orbitRel G X x y
  · obtain ⟨k, hk⟩ := h
    change k • y = x at hk
    have hfin : {g : G | g • y = x}.Finite := by
      refine ((Set.toFinite (stabilizer G x : Set G)).image (· * k)).subset ?_
      intro g hg
      refine ⟨g * k⁻¹, mem_stabilizer_iff.mpr ?_, inv_mul_cancel_right _ _⟩
      rw [mul_smul, ← hk, inv_smul_smul, hk]
      exact hg
    refine ⟨hfin, ?_⟩
    rw [ite_eq_left (show orbitRel G X x y from ⟨k, hk⟩), finsum_eq_sum_of_support_subset
      (s := hfin.toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
        (fun g hg => ite_eq_left (by simpa using hg)), Finset.sum_const, nsmul_one]
      have hc := card_smul_eq y k
      rw [hk, ← card_stabilizer_smul_eq k y, hk] at hc
      rw [← Nat.card_eq_card_finite_toFinset hfin, hc]
    · intro g hg
      apply hfin.mem_toFinset.mpr
      exact of_not_not (fun h => hg (ite_eq_right h))
  · constructor
    · exact Set.finite_empty.subset fun g hg => (h ⟨g, hg⟩).elim
    rw [ite_eq_right h]
    exact finsum_eq_zero_of_forall_eq_zero fun g => ite_eq_right (fun hg => h ⟨g, hg⟩)

variable [Finite (orbitRel.Quotient G A)] [∀ a : A, Finite (stabilizer G a)]
    (f : A → X) (he : ∀ (g : G) a, f (g • a) = g • f a)

include he in
open Classical in
private theorem fiber_count (x : X) [Finite (stabilizer G x)] :
    {a : A | f a = x}.Finite ∧
    (Nat.card {a : A | f a = x} : ℝ) * (Nat.card (stabilizer G x) : ℝ)⁻¹ =
    ∑ᶠ ω : orbitRel.Quotient G A, if orbitRel G X x (f ω.out) then
      (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ else 0 := by
  classical
  have hfin : {a : A | f a = x}.Finite := by
    let t (ω : orbitRel.Quotient G A) := {g : G | g • f ω.out = x}
    have ht (ω : orbitRel.Quotient G A) : (t ω).Finite := (transporterCard x (f ω.out)).1
    refine (Set.finite_iUnion (fun ω => (ht ω).image (fun g => g • ω.out))).subset ?_
    intro a ha
    let ω := Quotient.mk (orbitRel G A) a
    obtain ⟨g, hg⟩ : ∃ g : G, g • ω.out = a := Quotient.exact (Quotient.out_eq ω).symm
    exact Set.mem_iUnion.mpr ⟨ω, g, by change g • f ω.out = x; rw [← he, hg]; exact ha, hg⟩
  let u (a : A) : ℝ := if f a = x then 1 else 0
  have hu : u.support ⊆ {a | f a = x} := fun a ha => of_not_not fun h => ha (ite_eq_right h)
  have hc : ∑ᶠ a, u a = (Nat.card {a : A | f a = x} : ℝ) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset),
      Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun a ha => ite_eq_left (by simpa using ha)),
      Finset.sum_const, nsmul_one, Nat.card_eq_card_finite_toFinset hfin]
    exact fun a ha => hfin.mem_toFinset.mpr (hu ha)
  refine ⟨hfin, ?_⟩
  rw [← hc, finsum_eq_orbits (G := G) u (hfin.subset hu)]
  let _ := Fintype.ofFinite (orbitRel.Quotient G A)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h : ∑ᶠ g : G, u (g • ω.out) = if orbitRel G X x (f ω.out) then
      (Nat.card (stabilizer G x) : ℝ) else 0 := by
    simp only [u, he]; exact (transporterCard x (f ω.out)).2
  rw [h]
  split
  · rw [mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_one]
  · simp

include he in
/- Let `f` be an equivariant map from a set with finite stabilizers, between sets with finitely
many orbits, with at least `m x` points above each point `x` of finite stabilizer. The weighted sum
of the numbers `m x` over the orbits is at most the weighted orbit count of the domain. -/
theorem weight_of_fibers [Finite (orbitRel.Quotient G X)] (m : X → ℕ)
    (hm : ∀ x : X, Finite (stabilizer G x) → ∃ a : Fin (m x) → A,
      Function.Injective a ∧ ∀ i, f (a i) = x) :
    ∑ᶠ ω : orbitRel.Quotient G X, (m ω.out : ℝ) * (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ ≤
      weight G A := by
  classical
  let I := orbitRel.Quotient G X
  let J := orbitRel.Quotient G A
  let w (i : I) (j : J) := if orbitRel G X i.out (f j.out) then
    (Nat.card (stabilizer G j.out) : ℝ)⁻¹ else 0
  have h (i : I) : (m i.out : ℝ) * (Nat.card (stabilizer G i.out) : ℝ)⁻¹ ≤ ∑ᶠ j, w i j := by
    rcases finite_or_infinite (stabilizer G i.out) with hf | hf
    · obtain ⟨hs, hc⟩ := fiber_count f he i.out
      have := hs.to_subtype
      obtain ⟨a, ha, hfa⟩ := hm i.out hf
      have hle := Nat.card_le_card_of_injective
        (fun k => (⟨a k, hfa k⟩ : {a : A | f a = i.out}))
        (fun _ _ eq => ha (congrArg Subtype.val eq))
      rw [Nat.card_fin] at hle
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq hc
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero, mul_zero]
    exact finsum_nonneg fun j => by
      unfold w
      split
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      exact le_rfl
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  unfold weight
  rw [finsum_eq_sum_of_fintype]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let i : I := Quotient.mk (orbitRel G X) (f j.out)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact ite_eq_left (Quotient.exact (Quotient.out_eq i))
  · intro k _ hki
    exact ite_eq_right fun hk => hki ((Quotient.out_eq k).symm.trans (Quotient.sound hk))

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
