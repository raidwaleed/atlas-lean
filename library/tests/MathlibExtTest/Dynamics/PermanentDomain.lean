/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.PermanentDomain
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

open Filter PermanentDomain
open scoped NNReal

-- One positive constant trajectory admits strict bounds on both sides.
example : permanent Set.univ ({fun _ _ => 1} : Set (ℝ≥0 → Fin 1 → ℝ≥0))
    (fun _ _ _ _ => Set.mem_univ _) := by
  apply (permanent_iff_two_margins _ _ _).1.mpr
  refine ⟨1 / 2, 2, one_half_pos, zero_lt_two, ?_⟩
  rintro x hx _ i
  obtain rfl := Set.mem_singleton_iff.mp hx
  rw [liminf_const, limsup_const, NNReal.coe_one]
  exact ⟨EReal.coe_lt_coe_iff.mpr one_half_lt_one, EReal.coe_lt_coe_iff.mpr one_lt_two⟩

-- A nonempty domain without a strictly positive point imposes no bounds.
example (X : Set (ℝ≥0 → Fin 1 → ℝ≥0))
    (h : ∀ x ∈ X, x 0 ∈ ({0} : Set (Fin 1 → ℝ≥0)) → ∀ t, x t ∈ ({0} : Set (Fin 1 → ℝ≥0))) :
    permanent {0} X h := by
  apply (permanent_iff_two_margins _ _ h).2
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro v ⟨hv, hpos⟩
  obtain rfl := Set.mem_singleton_iff.mp hv
  exact lt_irrefl 0 (hpos 0)

-- Each positive constant has its own margin, but the family has no common one.
example : ¬ permanent Set.univ {x : ℝ≥0 → Fin 1 → ℝ≥0 | ∀ t, x t = x 0}
    (fun _ _ _ _ => Set.mem_univ _) := by
  rintro ⟨ε, hε, h⟩
  let c : ℝ≥0 := ⟨ε, hε.le⟩
  have hl := (h (fun _ _ => c) (fun _ => rfl) ⟨Set.mem_univ _, fun _ => hε⟩ 0).1
  rw [liminf_const] at hl
  exact lt_irrefl _ hl

-- An unbounded trajectory starting at one has infinite upper limit.
example : ¬ permanent Set.univ ({fun t _ => t + 1} : Set (ℝ≥0 → Fin 1 → ℝ≥0))
    (fun _ _ _ _ => Set.mem_univ _) := by
  rintro ⟨ε, _, h⟩
  have hu := (h _ (Set.mem_singleton _) ⟨Set.mem_univ _, fun _ => by simp⟩ 0).2
  have htop : limsup (fun t : ℝ≥0 => (((t + 1 : ℝ≥0) : ℝ) : EReal)) atTop = ⊤ := by
    apply Tendsto.limsup_eq
    apply EReal.tendsto_coe_nhds_top_iff.mpr
    apply NNReal.tendsto_coe_atTop.mpr
    exact tendsto_atTop_mono (fun t => le_add_of_nonneg_right zero_le_one) tendsto_id
  rw [htop] at hu
  exact not_top_lt hu
