/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Compact.ListPerturbation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Interval.Set.Nat

/-! # Signed lists of zero and the negative identity -/

open Filter Topology Module MathlibExt

local notation "H" => EuclideanSpace ℂ (Fin 2)
local notation "Op" => H →L[ℂ] H

private abbrev valid (T : Op) (p : ℕ → ℝ) :=
  Antitone p ∧ (∀ i, 0 ≤ p i) ∧ Tendsto p atTop (𝓝 0) ∧
    ∀ r : ℝ, 0 < r → Nat.card {j // p j = r} = finrank ℂ (End.eigenspace T.toLinearMap (r : ℂ))

private lemma empty_list : valid 0 0 := by
  refine ⟨antitone_const, fun _ ↦ le_rfl, tendsto_const_nhds, ?_⟩
  intro r hr
  have he : End.eigenspace (0 : Op).toLinearMap (r : ℂ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h : (r : ℂ) • x = 0 := (End.mem_eigenspace_iff.mp hx).symm
    exact (smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  change {j : ℕ | (0 : ℝ) = r}.ncard = _
  rw [he]
  simp [hr.ne]

private lemma identity_list : valid 1 (fun j ↦ if j < 2 then 1 else 0) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · dsimp only
    split <;> simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with j hj
    simp [hj.not_gt]
  intro r hr₀
  change {j : ℕ | (if j < 2 then (1 : ℝ) else 0) = r}.ncard = _
  by_cases hr : r = 1
  · subst r
    have he : End.eigenspace (1 : Op).toLinearMap (1 : ℂ) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      rw [End.mem_eigenspace_iff, one_smul]
      rfl
    have hs : {j : ℕ | (if j < 2 then (1 : ℝ) else 0) = 1} = Set.Iio 2 := by
      ext j
      simp
    rw [hs, Set.ncard_Iio_nat, Complex.ofReal_one, he]
    simp
  · have he : End.eigenspace (1 : Op).toLinearMap (r : ℂ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h : x = (r : ℂ) • x := End.mem_eigenspace_iff.mp hx
      have h' : ((r : ℂ) - 1) • x = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (by exact_mod_cast hr))
    rw [he]
    simp [Ne.symm hr, hr₀.ne, ite_eq_iff]

-- The existence theorem constructs the lists. Comparing each operator with itself
-- identifies the zero lists and the two copies of 1 followed by zeros for −I.
example : ∃ p q u v, valid 0 p ∧ valid 0 q ∧ valid (-1) u ∧ valid 1 v ∧
    ∀ j, p j = 0 ∧ q j = 0 ∧ v j = if j < 2 then 1 else 0 := by
  have hc : IsCompactOperator (1 : Op) := isCompactOperator_id
  have h0 : IsSelfAdjoint (0 : Op) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp
  have h1 : IsSelfAdjoint (1 : Op) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl
  obtain ⟨p, q, u, v, hp, hq, hu, hv, _⟩ := exists_compact_signed_lists_lipschitz
    0 (-1 : Op) isCompactOperator_zero hc.neg h0 h1.neg
  have hz0 : valid (-(0 : Op)) 0 := by rw [neg_zero]; exact empty_list
  have hn1 : valid (-(-1 : Op)) (fun j ↦ if j < 2 then 1 else 0) := by
    rw [neg_neg]
    exact identity_list
  have hz := compact_signed_lists_lipschitz 0 (0 : Op) isCompactOperator_zero
    isCompactOperator_zero h0 h0 p q 0 0 hp hq empty_list hz0
  have hn := compact_signed_lists_lipschitz (-1 : Op) (-1) hc.neg hc.neg h1.neg h1.neg
    u v u (fun j ↦ if j < 2 then 1 else 0) hu hv hu hn1
  change valid (-(0 : Op)) q at hq
  change valid (-(-1 : Op)) v at hv
  rw [neg_zero] at hq
  rw [neg_neg] at hv
  refine ⟨p, q, u, v, hp, hq, hu, hv, fun j ↦ ?_⟩
  simpa [sub_eq_zero, and_assoc] using And.intro (hz j) (hn j).2
