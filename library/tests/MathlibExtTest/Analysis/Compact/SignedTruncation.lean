/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Compact.SignedTruncation

/-! # Truncating scalar operators on the complex line -/

open Filter Module MathlibExt
open scoped Topology InnerProductSpace

local notation "Op" => ℂ →L[ℂ] ℂ

private theorem scalar_count (T : Op) (a r : ℝ) (hr : 0 < r)
    (h : ∀ x, T x = (a : ℂ) * x) :
    Nat.card {i : ℕ // (if i = 0 then a else 0) = r} =
      finrank ℂ (End.eigenspace T.toLinearMap (r : ℂ)) := by
  by_cases ha : a = r
  · subst a
    have htop : End.eigenspace T.toLinearMap (r : ℂ) = ⊤ := by
      refine top_unique fun x _ => End.mem_eigenspace_iff.mpr (h x)
    rw [htop, finrank_top, finrank_self, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun i j => Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
    have hz (i : {i : ℕ // (if i = 0 then r else 0) = r}) : i.val = 0 := by
      by_contra hi
      exact hr.ne (by simpa [hi] using i.property)
    exact (hz i).trans (hz j).symm
  · have hbot : End.eigenspace T.toLinearMap (r : ℂ) = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      have hx' : T x = (r : ℂ) * x := End.mem_eigenspace_iff.mp hx
      exact (mul_eq_mul_right_iff.mp ((h x).symm.trans hx')).resolve_left
        (Complex.ofReal_injective.ne ha)
    rw [hbot, finrank_bot, Nat.card_eq_zero]
    left
    refine ⟨fun i => ?_⟩
    have hi := i.property
    split at hi
    · exact ha hi
    · exact hr.ne hi

-- The case a = 0 has no active vectors on either side. For a > 0 only the first positive
-- entry is present, so every nonempty cut recovers the whole operator.
private theorem scalar_cut (a : ℝ) (ha : 0 ≤ a) :
    ∃ A : ℕ → Op, ∀ N, ‖(a : ℂ) • (1 : Op) - A N‖ = if N = 0 then a else 0 := by
  let T := (a : ℂ) • (1 : Op)
  let p (i : ℕ) := if i = 0 then a else 0
  have hp (i : ℕ) : 0 < p i → i = 0 := by
    intro hi
    by_contra h
    simp [p, h] at hi
  have hsub : Subsingleton {j // 0 < p j} :=
    ⟨fun i j => Subtype.ext ((hp _ i.property).trans (hp _ j.property).symm)⟩
  have hzero : ∀ r : ℝ, 0 < r → Nat.card {j : ℕ // (0 : ℝ) = r} =
      finrank ℂ (End.eigenspace (-T).toLinearMap (r : ℂ)) := by
    intro r hr
    have h := scalar_count (-T) (-a) r hr (fun x => by simp [T, smul_eq_mul])
    have hz (i : ℕ) : ((if i = 0 then -a else 0) = r) ↔ (0 : ℝ) = r := by
      split <;> simp [hr.ne, ne_of_lt (lt_of_le_of_lt (neg_nonpos.mpr ha) hr)]
    simpa only [hz] using h
  have hT : IsSelfAdjoint T := IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (.one _)
  have hp0 (i) : 0 ≤ p i := by unfold p; split <;> simp [ha]
  have hm : Antitone p := by
    intro i j hij
    by_cases hj : j = 0
    · simp [p, hj, Nat.eq_zero_of_le_zero (hj ▸ hij)]
    · simpa only [show p j = 0 by simp [p, hj]] using hp0 i
  have hlim : Tendsto p atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with i hi
    simp [p, hi.ne'])
  have hempty : IsEmpty {i : ℕ // 0 < (0 : ℝ)} := ⟨fun i => lt_irrefl _ i.property⟩
  obtain ⟨A, hA, _⟩ := compact_spectral_truncation T
    (isCompactOperator_of_locallyCompactSpace_dom T) hT p (fun _ => 0)
    ⟨hm, hp0, hlim, fun r hr => scalar_count T a r hr (fun x => rfl)⟩
    ⟨antitone_const, fun _ => le_rfl, tendsto_const_nhds, hzero⟩
    (fun _ => 1) (fun _ => 0) (by simp) (Orthonormal.of_isEmpty _) (by simp)
    (by intro i hi; simp [T, p, hp i hi]) (by simp) (by
      intro x
      by_cases h : a = 0
      · simp [h, T, p]
      · simp [T, h, RCLike.inner_apply, smul_eq_mul]
        exact ⟨fun hx _ _ => hx, fun hx => hx 0 (by simpa [p] using ha.lt_of_ne (Ne.symm h))⟩) (by
      intro x
      refine ⟨T x, 0, ?_, by simp, (sub_zero _).symm⟩
      simpa [p, T, RCLike.inner_apply, smul_eq_mul, apply_ite Complex.ofReal, ite_mul] using
        hasSum_ite_eq 0 (T x))
  refine ⟨A, fun N => ?_⟩
  have hN := (hA N).2.2.2.2.2.2
  exact hN.trans (max_eq_left (hp0 N))

example : ∃ A : ℕ → Op, ∀ N, A N = 0 := by
  have hz : ((0 : ℝ) : ℂ) • (1 : Op) = 0 := by ext; simp
  simpa only [hz, zero_sub, norm_neg, ite_self, norm_eq_zero] using scalar_cut 0 le_rfl

example : ∃ A : ℕ → Op, ∀ N, ‖(1 : Op) - A N‖ = if N = 0 then 1 else 0 := by
  simpa using scalar_cut 1 zero_le_one
